module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nicholas M. Boffi and Jean-Jacques E. Slotine, "Implicit Regularization and Momentum Algorithms in
Nonlinearly Parameterized Adaptive Control and Prediction", arXiv:1912.13154v7 (v7),
https://arxiv.org/abs/1912.13154; Neural Computation (2021) 33(3):590-673,
DOI: 10.1162/neco_a_01360 (https://doi.org/10.1162/neco_a_01360). Copyright (c) 2019-2023 Nicholas
M. Boffi and Jean-Jacques E. Slotine, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties per Section 5
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_1912_13154.SlidingBootstrap
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_1912_13154.BregmanAdaptation
import Papers.arxiv_1912_13154.SlidingFilter

/-!
# Natural Momentum Algorithms (Section 8)

This module formalizes the linearly parameterized Slotine–Li natural momentum algorithm from
Section 8 (concrete specialization of Proposition 8.1) and the two alternative natural momentum
laws from Section 8, Remark 8.1 of Boffi and Slotine, *Implicit Regularization and Momentum
Algorithms in Nonlinearly Parameterized Adaptive Control and Prediction* (`arXiv:1912.13154v7`):

1. **Mirror-velocity norm bound from strong convexity (`norm_v_hat_deriv_le`)**:
   for an $l$-strongly convex differentiable potential $\psi$, differentiating
   $l \|u - w\| \le \|\nabla\psi(u) - \nabla\psi(w)\|$ along $\frac{d}{dt}\nabla\psi(\hat{v}) =
   -\gamma s Y$ proves $\|\dot{\hat{v}}\| \le \frac{\gamma}{l} |s| \|Y\|$ internally without
   assuming an external derivative bound.
2. **Natural momentum law I (Section 8, linearly parameterized specialization of Proposition 8.1)**:
   for $\frac{d}{dt}\nabla\psi(\hat{v}) = -\gamma Y(\mathbf{x}, t)^\top s$ and
   $\dot{\hat{a}} = \beta \mathcal{N} (\hat{v} - \hat{a})$ coupled to the $(m + 1)$-st order
   sliding hierarchy `IsSlidingSystem` under local regressor boundedness
   `IsRegressorLocallyBounded Y`, with $l$-strongly convex $\psi$,
   $\mathcal{N} = 1 + \mu \|Y(\mathbf{x}, t)\|^2$, and
   $\mu > \frac{\gamma (1 + l^{-1})^2}{4 \beta \eta}$, the Lyapunov function
   $V = \frac{1}{2} s^2 + \frac{1}{\gamma} D_\psi(a, \hat{v}) + \frac{1}{2\gamma}
   \|\hat{a} - \hat{v}\|^2$ combined with `linearSliding_bootstrap` yields bounded
   $(s, \hat{v}, \hat{a}, \mathbf{x})$, bounded $\langle Y(\mathbf{x}, t), \hat{a} - a \rangle$,
   $s \in L^2$, $\hat{a} - \hat{v} \in L^2$, $s(t) \to 0$, and
   $\mathbf{x}(t) - \mathbf{x}_d(t) \to 0$.
3. **Natural momentum law II — mirror-domain coupling (Section 8, Remark 8.1, first variant)**:
   with $\frac{d}{dt} \nabla\psi(\hat{v}) = -\gamma Y(\mathbf{x}, t)^\top s$,
   $\frac{d}{dt} \nabla\psi(\hat{a}) = \beta \mathcal{N} (\nabla\psi(\hat{v}) -
   \nabla\psi(\hat{a}))$, $l$-strongly convex and $L$-smooth $\psi$, and the threshold
   $\mu > \frac{\gamma (l + L)^2}{4 \beta \eta l^3}$.
4. **Natural momentum law III — primal-difference coupling (Section 8, Remark 8.1, second
   variant)**:
   with $\frac{d}{dt} \nabla\psi(\hat{v}) = -\gamma Y(\mathbf{x}, t)^\top s$,
   $\frac{d}{dt} \nabla\psi(\hat{a}) = \beta \mathcal{N} (\hat{v} - \hat{a})$,
   $l$-strongly convex and $L$-smooth $\psi$, and the threshold
   $\mu > \frac{\gamma (l + L)^2}{4 \beta \eta l^2}$.
5. **Sharpness counterexample and non-Euclidean anisotropic witness**:
   `natural_momentum_prop7_2_counterexample` constructs an explicit closed-loop
   exponential-oscillatory trajectory on $p = 1$ with $0 < \gamma < 1$ showing that replacing
   $(l + L)^2$ by $(l + \gamma L)^2$ in the gain threshold does not suffice for convergence
   (`¬ Tendsto s atTop (𝓝 0)`), and `natural_momentum_witness` instantiates
   `natural_momentum_mirror_convergence` on a non-Euclidean anisotropic potential
   $\psi(\theta) = \frac{1}{2}\theta_0^2 + \theta_1^2$ ($0 < l = 1 < L = 2$,
   $\nabla\psi(a) \neq a$).

All declarations live in `namespace Papers.arxiv_1912_13154`.

## Main declarations

- `norm_v_hat_deriv_le`: mirror-velocity norm bound from strong convexity.
- `natural_momentum_convergence`: natural momentum law I (Section 8, Slotine–Li specialization of
  Proposition 8.1).
- `natural_momentum_mirror_convergence`: mirror-domain natural momentum law (Section 8,
  Remark 8.1).
- `natural_momentum_primal_convergence`: primal-difference natural momentum law (Section 8,
  Remark 8.1).
- `natural_momentum_prop7_2_counterexample`: closed-loop sharpness counterexample showing that the
  weaker threshold $\gamma (l + \gamma L)^2 / (4 \beta \eta l^3)$ fails when $0 < \gamma < 1$.
- `natural_momentum_witness`: active non-Euclidean anisotropic 2D witness verifying
  joint satisfiability of `natural_momentum_mirror_convergence`.

## Source correspondence

All references are to `arXiv:1912.13154v7`:
- Section 8 (Proposition 8.1, linearly parameterized example): `norm_v_hat_deriv_le`,
  `natural_momentum_convergence`.
- Section 8 (Remark 8.1): `natural_momentum_mirror_convergence`,
  `natural_momentum_primal_convergence`, `natural_momentum_prop7_2_counterexample`,
  `natural_momentum_witness`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_1912_13154

section Helpers

/-- **Derivative norm bound for a strongly convex mirror-descent update**:
if `ψ : E → ℝ` on a real Hilbert space is `l`-strongly convex (`l > 0`) and differentiable along
`v_hat : ℝ → E`, and `v_hat` has derivative `v'` at `t` while `τ ↦ gradient ψ (v_hat τ)` has
derivative `-(γ * s_t) • Y_t` at `t` (`γ ≥ 0`), then `‖v'‖ ≤ (γ / l) * |s_t| * ‖Y_t‖`. -/
theorem norm_v_hat_deriv_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ψ : E → ℝ} {v_hat : ℝ → E} {v' Y_t : E} {l γ s_t t : ℝ}
    (hl : 0 < l) (hγ : 0 ≤ γ)
    (hψ_sc : StrongConvexOn Set.univ l ψ)
    (hψ_diff : ∀ τ, DifferentiableAt ℝ ψ (v_hat τ))
    (hv_deriv : HasDerivAt v_hat v' t)
    (hv_law : HasDerivAt (fun τ ↦ gradient ψ (v_hat τ)) (-(γ * s_t) • Y_t) t) :
    ‖v'‖ ≤ (γ / l) * |s_t| * ‖Y_t‖ := by
  have hinv_lip : ∀ u w : ℝ,
      l * ‖v_hat u - v_hat w‖ ≤ ‖gradient ψ (v_hat u) - gradient ψ (v_hat w)‖ := fun u w ↦ by
    by_cases h0 : v_hat u - v_hat w = 0
    · rw [h0, norm_zero, mul_zero]; exact norm_nonneg _
    · have hpos : 0 < ‖v_hat u - v_hat w‖ := norm_pos_iff.mpr h0
      have hmono := gradient_strong_monotone_of_strongConvexOn hψ_sc (hψ_diff u) (hψ_diff w)
      have hcs := real_inner_le_norm (gradient ψ (v_hat u) - gradient ψ (v_hat w))
        (v_hat u - v_hat w)
      have hmul : (l * ‖v_hat u - v_hat w‖) * ‖v_hat u - v_hat w‖ ≤
          ‖gradient ψ (v_hat u) - gradient ψ (v_hat w)‖ * ‖v_hat u - v_hat w‖ := by
        calc (l * ‖v_hat u - v_hat w‖) * ‖v_hat u - v_hat w‖
            = l * ‖v_hat u - v_hat w‖ ^ 2 := by ring
          _ ≤ ⟪gradient ψ (v_hat u) - gradient ψ (v_hat w), v_hat u - v_hat w⟫ := hmono
          _ ≤ ‖gradient ψ (v_hat u) - gradient ψ (v_hat w)‖ * ‖v_hat u - v_hat w‖ := hcs
      exact le_of_mul_le_mul_right hmul hpos
  have hL : Tendsto (fun h : ℝ ↦ l * ‖h⁻¹ • (v_hat (t + h) - v_hat t)‖) (𝓝[>] 0)
      (𝓝 (l * ‖v'‖)) :=
    hv_deriv.tendsto_slope_zero_right.norm.const_mul l
  have hR : Tendsto
      (fun h : ℝ ↦ ‖h⁻¹ • (gradient ψ (v_hat (t + h)) - gradient ψ (v_hat t))‖) (𝓝[>] 0)
      (𝓝 ‖-(γ * s_t) • Y_t‖) :=
    hv_law.tendsto_slope_zero_right.norm
  have hev : ∀ᶠ h : ℝ in 𝓝[>] 0,
      l * ‖h⁻¹ • (v_hat (t + h) - v_hat t)‖ ≤
        ‖h⁻¹ • (gradient ψ (v_hat (t + h)) - gradient ψ (v_hat t))‖ := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hh_inv : 0 ≤ h⁻¹ := inv_nonneg.mpr hh.le
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hh_inv]
    calc l * (h⁻¹ * ‖v_hat (t + h) - v_hat t‖)
        = h⁻¹ * (l * ‖v_hat (t + h) - v_hat t‖) := by ring
      _ ≤ h⁻¹ * ‖gradient ψ (v_hat (t + h)) - gradient ψ (v_hat t)‖ :=
          mul_le_mul_of_nonneg_left (hinv_lip (t + h) t) hh_inv
  have hlim_le := le_of_tendsto_of_tendsto hL hR hev
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg hγ] at hlim_le
  have hdiv := (le_div_iff₀' hl).mpr hlim_le
  have hrhs : (γ * |s_t| * ‖Y_t‖) / l = (γ / l) * |s_t| * ‖Y_t‖ := by ring
  rwa [hrhs] at hdiv

private lemma continuous_of_norm_sub_le {E : Type*} [NormedAddCommGroup E]
    {g : E → E} {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ u w, ‖g u - g w‖ ≤ L * ‖u - w‖) :
    Continuous g := by
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε / (L + 1), by positivity, fun w hw ↦ ?_⟩
  rw [dist_eq_norm] at hw ⊢
  calc ‖g w - g u‖
      ≤ L * ‖w - u‖ := hlip w u
    _ ≤ (L + 1) * ‖w - u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hw (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity : (0 : ℝ) < L + 1).ne'

private lemma natMom_two_bregman_bd {p : ℕ}
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    {s : ℝ → ℝ}
    {a_hat v_hat : ℝ → EuclideanSpace ℝ (Fin p)}
    {a : EuclideanSpace ℝ (Fin p)} {l γ V₀ : ℝ}
    (hl : 0 < l) (hγ : 0 < γ)
    (hD_lb : ∀ u w, (l / 2) * ‖u - w‖ ^ 2 ≤ bregmanDivergence ψ u w)
    (hV_le : ∀ t ≥ (0 : ℝ),
      (1 / 2 : ℝ) * s t ^ 2 + (1 / γ) * bregmanDivergence ψ a (v_hat t) +
        (1 / γ) * bregmanDivergence ψ (v_hat t) (a_hat t) ≤ V₀) :
    ∃ B ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |s t| ≤ B ∧ ‖v_hat t - a‖ ≤ B ∧ ‖a_hat t - v_hat t‖ ≤ B := by
  obtain ⟨B, hB_nn, hBs, hBv⟩ :
      ∃ B ≥ (0 : ℝ), Real.sqrt (2 * V₀) ≤ B ∧ Real.sqrt (2 * γ * V₀ / l) ≤ B :=
    ⟨max (Real.sqrt (2 * V₀)) (Real.sqrt (2 * γ * V₀ / l)),
      le_max_of_le_left (Real.sqrt_nonneg _), le_max_left _ _, le_max_right _ _⟩
  refine ⟨B, hB_nn, fun t ht ↦ ?_⟩
  have hVt := hV_le t ht
  have hD1 : 0 ≤ bregmanDivergence ψ a (v_hat t) :=
    (by positivity : 0 ≤ (l / 2) * ‖a - v_hat t‖ ^ 2).trans (hD_lb a (v_hat t))
  have hD2 : 0 ≤ bregmanDivergence ψ (v_hat t) (a_hat t) :=
    (by positivity : 0 ≤ (l / 2) * ‖v_hat t - a_hat t‖ ^ 2).trans (hD_lb (v_hat t) (a_hat t))
  have hs_nn : 0 ≤ (1 / 2 : ℝ) * s t ^ 2 := by positivity
  have hs2 : s t ^ 2 ≤ 2 * V₀ := by
    have : 0 ≤ (1 / γ) * bregmanDivergence ψ a (v_hat t) := by positivity
    have : 0 ≤ (1 / γ) * bregmanDivergence ψ (v_hat t) (a_hat t) := by positivity
    linarith
  have hv2 : ‖v_hat t - a‖ ^ 2 ≤ 2 * γ * V₀ / l := by
    have h1 : (1 / γ) * ((l / 2) * ‖v_hat t - a‖ ^ 2) ≤ V₀ := by
      have hlb := hD_lb a (v_hat t); rw [norm_sub_rev] at hlb
      have hmul := mul_le_mul_of_nonneg_left hlb (show (0 : ℝ) ≤ 1 / γ by positivity)
      have : 0 ≤ (1 / γ) * bregmanDivergence ψ (v_hat t) (a_hat t) := by positivity
      linarith
    rw [le_div_iff₀ hl]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * γ)
    have h3 : (2 * γ) * ((1 / γ) * ((l / 2) * ‖v_hat t - a‖ ^ 2)) = l * ‖v_hat t - a‖ ^ 2 := by
      field_simp [hγ.ne']
    linarith
  have hd2 : ‖a_hat t - v_hat t‖ ^ 2 ≤ 2 * γ * V₀ / l := by
    have h1 : (1 / γ) * ((l / 2) * ‖a_hat t - v_hat t‖ ^ 2) ≤ V₀ := by
      have hlb := hD_lb (v_hat t) (a_hat t); rw [norm_sub_rev] at hlb
      have hmul := mul_le_mul_of_nonneg_left hlb (show (0 : ℝ) ≤ 1 / γ by positivity)
      have : 0 ≤ (1 / γ) * bregmanDivergence ψ a (v_hat t) := by positivity
      linarith
    rw [le_div_iff₀ hl]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * γ)
    have h3 : (2 * γ) * ((1 / γ) * ((l / 2) * ‖a_hat t - v_hat t‖ ^ 2)) =
        l * ‖a_hat t - v_hat t‖ ^ 2 := by field_simp [hγ.ne']
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt hs2).trans hBs
  · rw [← Real.sqrt_sq (norm_nonneg _)]; exact (Real.sqrt_le_sqrt hv2).trans hBv
  · rw [← Real.sqrt_sq (norm_nonneg _)]; exact (Real.sqrt_le_sqrt hd2).trans hBv

private lemma half_norm_sq_strongConvexOn {p : ℕ} :
    StrongConvexOn Set.univ (1 : ℝ) (fun θ : EuclideanSpace ℝ (Fin p) ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ α β hα hβ hαβ ↦ ?_⟩
  dsimp only
  rw [smul_eq_mul, smul_eq_mul]
  have hβ_eq : β = 1 - α := by linarith
  have hexp1 : ‖α • u + β • v‖ ^ 2 = α ^ 2 * ‖u‖ ^ 2 + 2 * α * β * ⟪u, v⟫ + β ^ 2 * ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      RCLike.conj_to_real, RCLike.conj_to_real, real_inner_comm v u,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have hexp2 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫ + ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm v u, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  rw [hexp1, hexp2, hβ_eq]
  linarith [show α * ((1 / 2 : ℝ) * ‖u‖ ^ 2) + (1 - α) * ((1 / 2 : ℝ) * ‖v‖ ^ 2) -
    α * (1 - α) * ((1 / 2 : ℝ) * (1 : ℝ) * (‖u‖ ^ 2 - 2 * ⟪u, v⟫ + ‖v‖ ^ 2)) -
    (1 / 2 : ℝ) * (α ^ 2 * ‖u‖ ^ 2 + 2 * α * (1 - α) * ⟪u, v⟫ + (1 - α) ^ 2 * ‖v‖ ^ 2) = 0 by ring]

private lemma natMom_cross_bound {A B_w c_coeff s_t w : ℝ}
    (hA : 0 < A) (hprod : 4 * A * B_w = c_coeff ^ 2) :
    c_coeff * |s_t| * w ≤ A * s_t ^ 2 + B_w * w ^ 2 := by
  have hsq : 0 ≤ (2 * A * |s_t| - c_coeff * w) ^ 2 := sq_nonneg _
  have hmul : 4 * A * (c_coeff * |s_t| * w) ≤ 4 * A * (A * s_t ^ 2 + B_w * w ^ 2) := by
    have habs : |s_t| ^ 2 = s_t ^ 2 := sq_abs _
    have hr : 4 * A * (A * s_t ^ 2 + B_w * w ^ 2) =
        (2 * A) ^ 2 * s_t ^ 2 + c_coeff ^ 2 * w ^ 2 := by
      calc 4 * A * (A * s_t ^ 2 + B_w * w ^ 2)
          = (2 * A) ^ 2 * s_t ^ 2 + (4 * A * B_w) * w ^ 2 := by ring
        _ = (2 * A) ^ 2 * s_t ^ 2 + c_coeff ^ 2 * w ^ 2 := by rw [hprod]
    rw [hr]; nlinarith
  exact le_of_mul_le_mul_left hmul (by positivity)

private lemma threshold_ratio_margin {r μ : ℝ} (hr : 0 < r) (hμ : r < μ) :
    0 < μ ∧ 0 < r / μ ∧ r / μ < 1 ∧ 0 < 1 - r / μ := by
  have hμ_pos : 0 < μ := hr.trans hμ
  have hθ_pos : 0 < r / μ := div_pos hr hμ_pos
  have hθ_lt_one : r / μ < 1 := (div_lt_one hμ_pos).mpr hμ
  exact ⟨hμ_pos, hθ_pos, hθ_lt_one, sub_pos.mpr hθ_lt_one⟩

private lemma natMom_two_bregman_nonneg {p : ℕ} {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    {s : ℝ → ℝ} {a_hat v_hat : ℝ → EuclideanSpace ℝ (Fin p)}
    {a : EuclideanSpace ℝ (Fin p)} {l γ : ℝ} (hl : 0 < l) (hγ : 0 < γ)
    (hD_lb : ∀ u w, (l / 2) * ‖u - w‖ ^ 2 ≤ bregmanDivergence ψ u w) (t : ℝ) :
    0 ≤ (1 / 2 : ℝ) * s t ^ 2 + (1 / γ) * bregmanDivergence ψ a (v_hat t) +
      (1 / γ) * bregmanDivergence ψ (v_hat t) (a_hat t) := by
  have h1 : 0 ≤ bregmanDivergence ψ a (v_hat t) :=
    (by positivity : 0 ≤ (l / 2) * ‖a - v_hat t‖ ^ 2).trans (hD_lb a (v_hat t))
  have h2 : 0 ≤ bregmanDivergence ψ (v_hat t) (a_hat t) :=
    (by positivity : 0 ≤ (l / 2) * ‖v_hat t - a_hat t‖ ^ 2).trans (hD_lb (v_hat t) (a_hat t))
  positivity

private lemma natMom_s_inner_le {p : ℕ} {s : ℝ} {x y : EuclideanSpace ℝ (Fin p)} :
    s * ⟪x, y⟫ ≤ |s| * (‖x‖ * ‖y‖) := by
  have ha : s * ⟪x, y⟫ ≤ |s| * |⟪x, y⟫| := by rw [← abs_mul]; exact le_abs_self _
  have hb := abs_real_inner_le_norm x y
  nlinarith [abs_nonneg s]

private lemma natMom_bootstrap_finish {m p : ℕ}
    {x x_d : ℝ → EuclideanSpace ℝ (Fin (m + 1))}
    {s : ℝ → ℝ}
    {Y : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → EuclideanSpace ℝ (Fin p)}
    {a_hat v_hat : ℝ → EuclideanSpace ℝ (Fin p)}
    {a : EuclideanSpace ℝ (Fin p)} {lam η B_d B : ℝ}
    (hη : 0 < η)
    (hsys : IsSlidingSystem lam x x_d s)
    (hx_d : ∀ t ≥ (0 : ℝ), ‖x_d t‖ ≤ B_d)
    (hY_loc : IsRegressorLocallyBounded Y)
    (hs_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt s (-η * s t + ⟪Y (x t) t, a_hat t - a⟫) t)
    (hB_nn : 0 ≤ B)
    (hbd : ∀ t ≥ (0 : ℝ), |s t| ≤ B ∧ ‖v_hat t - a‖ ≤ B ∧ ‖a_hat t - v_hat t‖ ≤ B)
    (hs_L2 : IntegrableOn (fun t ↦ s t ^ 2) (Ici (0 : ℝ)) volume)
    (hdiff_L2 : IntegrableOn (fun t ↦ ‖a_hat t - v_hat t‖ ^ 2) (Ici (0 : ℝ)) volume) :
    (∃ B_s ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |s t| ≤ B_s) ∧
    (∃ B_v ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖v_hat t‖ ≤ B_v) ∧
    (∃ B_a ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖a_hat t‖ ≤ B_a) ∧
    (∃ B_x ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ B_x) ∧
    (∃ B_f ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |⟪Y (x t) t, a_hat t - a⟫| ≤ B_f) ∧
    IntegrableOn (fun t ↦ s t ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ ‖a_hat t - v_hat t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    Tendsto s atTop (𝓝 0) ∧
    Tendsto (fun t ↦ x t - x_d t) atTop (𝓝 0) := by
  have hB_d : 0 ≤ B_d := (norm_nonneg (x_d 0)).trans (hx_d 0 le_rfl)
  have hv_norm : ∀ t ≥ (0 : ℝ), ‖v_hat t‖ ≤ B + ‖a‖ := fun t ht ↦ by
    calc ‖v_hat t‖ = ‖(v_hat t - a) + a‖ := by rw [sub_add_cancel]
      _ ≤ ‖v_hat t - a‖ + ‖a‖ := norm_add_le _ _
      _ ≤ B + ‖a‖ := add_le_add_left (hbd t ht).2.1 ‖a‖
  have ha_sub : ∀ t ≥ (0 : ℝ), ‖a_hat t - a‖ ≤ 2 * B := fun t ht ↦ by
    calc ‖a_hat t - a‖ = ‖(a_hat t - v_hat t) + (v_hat t - a)‖ := by abel_nf
      _ ≤ ‖a_hat t - v_hat t‖ + ‖v_hat t - a‖ := norm_add_le _ _
      _ ≤ 2 * B := by linarith [(hbd t ht).2.1, (hbd t ht).2.2]
  have ha_norm : ∀ t ≥ (0 : ℝ), ‖a_hat t‖ ≤ 2 * B + ‖a‖ := fun t ht ↦ by
    calc ‖a_hat t‖ = ‖(a_hat t - a) + a‖ := by rw [sub_add_cancel]
      _ ≤ ‖a_hat t - a‖ + ‖a‖ := norm_add_le _ _
      _ ≤ 2 * B + ‖a‖ := add_le_add_left (ha_sub t ht) ‖a‖
  obtain ⟨hx_bd, _, hf_bd, hs_lim, hx_lim⟩ :=
    linearSliding_bootstrap hη hsys hB_d hx_d hY_loc hB_nn (fun t ht ↦ (hbd t ht).1)
      (by positivity : (0 : ℝ) ≤ 2 * B) ha_sub hs_deriv hs_L2
  exact ⟨⟨B, hB_nn, fun t ht ↦ (hbd t ht).1⟩,
    ⟨B + ‖a‖, by positivity, hv_norm⟩,
    ⟨2 * B + ‖a‖, by positivity, ha_norm⟩,
    hx_bd, hf_bd, hs_L2, hdiff_L2, hs_lim, hx_lim⟩

private lemma natMom_two_bregman_finish {m p : ℕ} {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    {x x_d : ℝ → EuclideanSpace ℝ (Fin (m + 1))}
    {s g : ℝ → ℝ}
    {Y : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → EuclideanSpace ℝ (Fin p)}
    {a_hat v_hat : ℝ → EuclideanSpace ℝ (Fin p)}
    {a : EuclideanSpace ℝ (Fin p)} {lam l η γ θ c_d B_d : ℝ}
    (hl : 0 < l) (hη : 0 < η) (hγ : 0 < γ) (hc_d : 0 < c_d) (hε : 0 < 1 - θ)
    (hsys : IsSlidingSystem lam x x_d s)
    (hx_d : ∀ t ≥ (0 : ℝ), ‖x_d t‖ ≤ B_d)
    (hY_loc : IsRegressorLocallyBounded Y)
    (hψ_sc : StrongConvexOn Set.univ l ψ) (hψ_diff : ∀ w, DifferentiableAt ℝ ψ w)
    (hs_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt s (-η * s t + ⟪Y (x t) t, a_hat t - a⟫) t)
    (hs_cont : ContinuousOn s (Ici (0 : ℝ)))
    (ha_cont : ContinuousOn a_hat (Ici (0 : ℝ)))
    (hv_cont : ContinuousOn v_hat (Ici (0 : ℝ)))
    (hg_int : IntegrableOn g (Ici (0 : ℝ)) volume)
    (hV_le : ∀ t ≥ (0 : ℝ),
      (1 / 2 : ℝ) * s t ^ 2 + (1 / γ) * bregmanDivergence ψ a (v_hat t) +
        (1 / γ) * bregmanDivergence ψ (v_hat t) (a_hat t) ≤
        (1 / 2 : ℝ) * s 0 ^ 2 + (1 / γ) * bregmanDivergence ψ a (v_hat 0) +
          (1 / γ) * bregmanDivergence ψ (v_hat 0) (a_hat 0))
    (hs_g : ∀ t ≥ (0 : ℝ), ((1 - θ) * η) * s t ^ 2 ≤ g t)
    (hd_g : ∀ t ≥ (0 : ℝ), c_d * ‖a_hat t - v_hat t‖ ^ 2 ≤ g t) :
    (∃ B_s ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |s t| ≤ B_s) ∧
    (∃ B_v ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖v_hat t‖ ≤ B_v) ∧
    (∃ B_a ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖a_hat t‖ ≤ B_a) ∧
    (∃ B_x ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ B_x) ∧
    (∃ B_f ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |⟪Y (x t) t, a_hat t - a⟫| ≤ B_f) ∧
    IntegrableOn (fun t ↦ s t ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ ‖a_hat t - v_hat t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    Tendsto s atTop (𝓝 0) ∧
    Tendsto (fun t ↦ x t - x_d t) atTop (𝓝 0) := by
  have hD_lb : ∀ u w, (l / 2) * ‖u - w‖ ^ 2 ≤ bregmanDivergence ψ u w := fun u w ↦
    bregmanDivergence_ge_strongConvex hψ_sc (hψ_diff w) u
  have hs_L2 : IntegrableOn (fun t ↦ s t ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul (mul_pos hε hη) (hs_cont.pow 2)
      (fun _ _ ↦ sq_nonneg _) hs_g hg_int
  have hdiff_L2 : IntegrableOn (fun t ↦ ‖a_hat t - v_hat t‖ ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul hc_d ((ha_cont.sub hv_cont).norm.pow 2)
      (fun _ _ ↦ sq_nonneg _) hd_g hg_int
  obtain ⟨B, hB_nn, hbd⟩ := natMom_two_bregman_bd (a := a) hl hγ hD_lb hV_le
  exact natMom_bootstrap_finish hη hsys hx_d hY_loc hs_deriv hB_nn hbd hs_L2 hdiff_L2

private lemma natMom_s_breg_deriv_add {p : ℕ} {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    {s : ℝ → ℝ} {Y_tr a_hat v_hat v_hat' : ℝ → EuclideanSpace ℝ (Fin p)}
    {a : EuclideanSpace ℝ (Fin p)} {η γ t : ℝ} (hγ : 0 < γ)
    (hψ_diff : ∀ τ, DifferentiableAt ℝ ψ (v_hat τ))
    (hs_deriv : HasDerivAt s (-η * s t + ⟪Y_tr t, a_hat t - a⟫) t)
    (hv_deriv : HasDerivAt v_hat (v_hat' t) t)
    (hv_law : HasDerivAt (fun r ↦ gradient ψ (v_hat r)) (-(γ * s t) • Y_tr t) t) :
    HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * s τ ^ 2 + (1 / γ) * bregmanDivergence ψ a (v_hat τ))
      (-η * s t ^ 2 + s t * ⟪a_hat t - v_hat t, Y_tr t⟫) t := by
  have h1 : HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * s τ ^ 2)
      (s t * (-η * s t + ⟪Y_tr t, a_hat t - a⟫)) t := by
    refine ((hs_deriv.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv ?_; ring
  have h2 := (hasDerivAt_bregmanDivergence_right (a := a) hψ_diff hv_deriv hv_law).const_mul (1 / γ)
  refine (h1.fun_add h2).congr_deriv ?_
  have hsplit : a_hat t - a = (a_hat t - v_hat t) + (v_hat t - a) := by abel
  rw [hsplit, inner_add_right, real_inner_comm (a_hat t - v_hat t) (Y_tr t),
    real_inner_comm (v_hat t - a) (Y_tr t), inner_smul_right]
  field_simp [hγ.ne']
  ring

private lemma natMom_grad_v'_le {p : ℕ} {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    {L l γ s_t : ℝ} {a_hat_t v_hat_t v_hat'_t Y_t : EuclideanSpace ℝ (Fin p)}
    (hl : 0 < l) (hL : 0 ≤ L) (hγ : 0 < γ)
    (hψ_lip : ∀ u w, ‖gradient ψ u - gradient ψ w‖ ≤ L * ‖u - w‖)
    (hv'_bd : ‖v_hat'_t‖ ≤ (γ / l) * |s_t| * ‖Y_t‖) :
    (1 / γ) * ⟪gradient ψ v_hat_t - gradient ψ a_hat_t, v_hat'_t⟫ ≤
      (L / l) * |s_t| * (‖a_hat_t - v_hat_t‖ * ‖Y_t‖) := by
  have ha : ⟪gradient ψ v_hat_t - gradient ψ a_hat_t, v_hat'_t⟫ ≤
      ‖gradient ψ v_hat_t - gradient ψ a_hat_t‖ * ‖v_hat'_t‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  have hlip := hψ_lip v_hat_t a_hat_t
  rw [norm_sub_rev v_hat_t a_hat_t] at hlip
  have hb : ‖gradient ψ v_hat_t - gradient ψ a_hat_t‖ * ‖v_hat'_t‖ ≤
      (L * ‖a_hat_t - v_hat_t‖) * ((γ / l) * |s_t| * ‖Y_t‖) :=
    mul_le_mul hlip hv'_bd (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))
  have hc := mul_le_mul_of_nonneg_left (ha.trans hb) (show (0 : ℝ) ≤ 1 / γ by positivity)
  have heq : (1 / γ) * (L * ‖a_hat_t - v_hat_t‖ * (γ / l * |s_t| * ‖Y_t‖)) =
      (L / l) * |s_t| * (‖a_hat_t - v_hat_t‖ * ‖Y_t‖) := by field_simp [hγ.ne', hl.ne']
  linarith

private lemma natMom_cont_package {p : ℕ}
    {s s' : ℝ → ℝ}
    {Y_tr a_hat a_hat' v_hat v_hat' : ℝ → EuclideanSpace ℝ (Fin p)} {μ c_s c_d : ℝ}
    (hs_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt s (s' t) t)
    (ha_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt a_hat (a_hat' t) t)
    (hv_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt v_hat (v_hat' t) t)
    (hY_cont : ContinuousOn Y_tr (Ici (0 : ℝ))) :
    ContinuousOn s (Ici (0 : ℝ)) ∧
    ContinuousOn a_hat (Ici (0 : ℝ)) ∧
    ContinuousOn v_hat (Ici (0 : ℝ)) ∧
    ContinuousOn (fun t ↦ 1 + μ * ‖Y_tr t‖ ^ 2) (Ici (0 : ℝ)) ∧
    ContinuousOn (fun t ↦ c_s * s t ^ 2 + c_d * ‖a_hat t - v_hat t‖ ^ 2) (Ici (0 : ℝ)) := by
  have hs : ContinuousOn s (Ici (0 : ℝ)) := fun t ht ↦
    (hs_deriv t ht).continuousAt.continuousWithinAt
  have ha : ContinuousOn a_hat (Ici (0 : ℝ)) := fun t ht ↦
    (ha_deriv t ht).continuousAt.continuousWithinAt
  have hv : ContinuousOn v_hat (Ici (0 : ℝ)) := fun t ht ↦
    (hv_deriv t ht).continuousAt.continuousWithinAt
  exact ⟨hs, ha, hv,
    continuousOn_const.add (continuousOn_const.mul (hY_cont.norm.pow 2)),
    (continuousOn_const.mul (hs.pow 2)).add (continuousOn_const.mul ((ha.sub hv).norm.pow 2))⟩

end Helpers

/-! ### 1. Natural Momentum Law I -/

section NaturalMomentum

variable {m p : ℕ}

/-- **Natural gradient momentum law I** (Section 8, Slotine–Li specialization of Proposition 8.1,
label: `prop:local_ho_sg_rie`):
consider the `(m + 1)`-st order sliding hierarchy `IsSlidingSystem lam x x_d s` with bounded
desired trajectory `x_d`, locally bounded regressor `IsRegressorLocallyBounded Y`, error dynamics
`s' = -η s + ⟪Y(x, t), a_hat - a⟫`, mirror update `d/dt ∇ψ(v_hat) = -γ s Y(x, t)`, and momentum
coupling `a_hat' = β (1 + μ ‖Y(x, t)‖^2) (v_hat - a_hat)` for an `l`-strongly convex differentiable
potential `ψ` with `η, γ, β, l > 0` and `μ > γ * (1 + l⁻¹)^2 / (4 * β * η)`.
Then `(s, v_hat, a_hat, x)` and `⟪Y(x, t), a_hat - a⟫` remain bounded on `[0, ∞)`,
`s^2` and `‖a_hat - v_hat‖^2` are integrable on `[0, ∞)`, `s(t) → 0`, and `x(t) - x_d(t) → 0`. -/
theorem natural_momentum_convergence
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    {x x_d : ℝ → EuclideanSpace ℝ (Fin (m + 1))}
    {s : ℝ → ℝ}
    {Y : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → EuclideanSpace ℝ (Fin p)}
    {a_hat v_hat v_hat' : ℝ → EuclideanSpace ℝ (Fin p)}
    {a : EuclideanSpace ℝ (Fin p)} {lam l η γ β μ B_d : ℝ}
    (hl : 0 < l) (hη : 0 < η) (hγ : 0 < γ) (hβ : 0 < β)
    (hμ : γ * (1 + l⁻¹) ^ 2 / (4 * β * η) < μ)
    (hsys : IsSlidingSystem lam x x_d s)
    (hx_d : ∀ t ≥ (0 : ℝ), ‖x_d t‖ ≤ B_d)
    (hY_loc : IsRegressorLocallyBounded Y)
    (hψ_sc : StrongConvexOn Set.univ l ψ)
    (hψ_diff : ∀ w, DifferentiableAt ℝ ψ w)
    (hs_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt s (-η * s t + ⟪Y (x t) t, a_hat t - a⟫) t)
    (hv_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt v_hat (v_hat' t) t)
    (hv_law : ∀ t ≥ (0 : ℝ),
      HasDerivAt (fun r ↦ gradient ψ (v_hat r)) (-(γ * s t) • Y (x t) t) t)
    (ha_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt a_hat ((β * (1 + μ * ‖Y (x t) t‖ ^ 2)) • (v_hat t - a_hat t)) t)
    (hY_cont : ContinuousOn (fun t ↦ Y (x t) t) (Ici (0 : ℝ)))
    (hv'_cont : ContinuousOn v_hat' (Ici (0 : ℝ))) :
    (∃ B_s ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |s t| ≤ B_s) ∧
    (∃ B_v ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖v_hat t‖ ≤ B_v) ∧
    (∃ B_a ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖a_hat t‖ ≤ B_a) ∧
    (∃ B_x ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ B_x) ∧
    (∃ B_f ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |⟪Y (x t) t, a_hat t - a⟫| ≤ B_f) ∧
    IntegrableOn (fun t ↦ s t ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ ‖a_hat t - v_hat t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    Tendsto s atTop (𝓝 0) ∧
    Tendsto (fun t ↦ x t - x_d t) atTop (𝓝 0) := by
  have hv'_bd : ∀ t ≥ (0 : ℝ), ‖v_hat' t‖ ≤ (γ / l) * |s t| * ‖Y (x t) t‖ := fun t ht ↦
    norm_v_hat_deriv_le hl hγ.le hψ_sc (fun τ ↦ hψ_diff (v_hat τ)) (hv_deriv t ht) (hv_law t ht)
  obtain ⟨hμ_pos, hθ_pos, _, hε_pos⟩ :=
    threshold_ratio_margin (by positivity : 0 < γ * (1 + l⁻¹) ^ 2 / (4 * β * η)) hμ
  set θ : ℝ := (γ * (1 + l⁻¹) ^ 2 / (4 * β * η)) / μ
  set ε : ℝ := 1 - θ
  set N : ℝ → ℝ := fun t ↦ 1 + μ * ‖Y (x t) t‖ ^ 2
  set V : ℝ → ℝ := fun τ ↦
    (1 / 2 : ℝ) * s τ ^ 2 + (1 / γ) * bregmanDivergence ψ a (v_hat τ) +
      (1 / (2 * γ)) * ‖a_hat τ - v_hat τ‖ ^ 2
  set V' : ℝ → ℝ := fun t ↦
    -η * s t ^ 2 + s t * ⟪a_hat t - v_hat t, Y (x t) t⟫ -
      (β * N t / γ) * ‖a_hat t - v_hat t‖ ^ 2 - (1 / γ) * ⟪a_hat t - v_hat t, v_hat' t⟫
  set g : ℝ → ℝ := fun t ↦ ε * η * s t ^ 2 + (β / γ) * ‖a_hat t - v_hat t‖ ^ 2
  have hD_lb : ∀ τ, (l / 2) * ‖v_hat τ - a‖ ^ 2 ≤ bregmanDivergence ψ a (v_hat τ) := fun τ ↦ by
    have h0 := bregmanDivergence_ge_strongConvex hψ_sc (hψ_diff (v_hat τ)) a
    rwa [norm_sub_rev] at h0
  have hV_nn : ∀ t ≥ (0 : ℝ), 0 ≤ V t := fun t _ ↦ by
    have hD : 0 ≤ bregmanDivergence ψ a (v_hat t) :=
      (by positivity : 0 ≤ (l / 2) * ‖v_hat t - a‖ ^ 2).trans (hD_lb t)
    dsimp [V]; positivity
  have hV_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt V (V' t) t := fun t ht ↦ by
    have h12 := natMom_s_breg_deriv_add hγ (fun τ ↦ hψ_diff (v_hat τ)) (hs_deriv t ht)
      (hv_deriv t ht) (hv_law t ht)
    have h3 : HasDerivAt (fun τ ↦ (1 / (2 * γ)) * ‖a_hat τ - v_hat τ‖ ^ 2)
        ((1 / γ) * ⟪a_hat t - v_hat t, (β * N t) • (v_hat t - a_hat t) - v_hat' t⟫) t := by
      have hdiff := (ha_deriv t ht).sub (hv_deriv t ht)
      have hd := hdiff.inner ℝ hdiff
      simp only [real_inner_self_eq_norm_sq] at hd
      refine (hd.const_mul (1 / (2 * γ))).congr_deriv ?_
      change (1 / (2 * γ)) *
        (⟪a_hat t - v_hat t, (β * N t) • (v_hat t - a_hat t) - v_hat' t⟫ +
          ⟪(β * N t) • (v_hat t - a_hat t) - v_hat' t, a_hat t - v_hat t⟫) =
        (1 / γ) * ⟪a_hat t - v_hat t, (β * N t) • (v_hat t - a_hat t) - v_hat' t⟫
      rw [real_inner_comm _ (a_hat t - v_hat t)]
      ring
    refine (h12.fun_add h3).congr_deriv ?_
    have hneg_va : v_hat t - a_hat t = -(a_hat t - v_hat t) := by abel
    rw [inner_sub_right, inner_smul_right, hneg_va, inner_neg_right, real_inner_self_eq_norm_sq]
    dsimp [V', N]
    ring
  obtain ⟨hs_cont, ha_cont, hv_cont, hN_cont, hg_cont⟩ :=
    natMom_cont_package (μ := μ) (c_s := ε * η) (c_d := β / γ) hs_deriv ha_deriv hv_deriv hY_cont
  have hV'_cont : ContinuousOn V' (Ici (0 : ℝ)) :=
    (((continuousOn_const.mul (hs_cont.pow 2)).add
      (hs_cont.mul ((ha_cont.sub hv_cont).inner hY_cont))).sub
      (((continuousOn_const.mul hN_cont).div_const γ).mul
        ((ha_cont.sub hv_cont).norm.pow 2))).sub
      (continuousOn_const.mul ((ha_cont.sub hv_cont).inner hv'_cont))
  have hdec : ∀ t ≥ (0 : ℝ), V' t ≤ -g t := fun t ht ↦ by
    set w := ‖a_hat t - v_hat t‖ * ‖Y (x t) t‖
    have h1 : s t * ⟪a_hat t - v_hat t, Y (x t) t⟫ ≤ |s t| * w := natMom_s_inner_le
    have h2 : -(1 / γ) * ⟪a_hat t - v_hat t, v_hat' t⟫ ≤ l⁻¹ * |s t| * w := by
      have ha : -⟪a_hat t - v_hat t, v_hat' t⟫ ≤ ‖a_hat t - v_hat t‖ * ‖v_hat' t‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      have hb := mul_le_mul_of_nonneg_left (hv'_bd t ht) (norm_nonneg (a_hat t - v_hat t))
      have hc := mul_le_mul_of_nonneg_left (ha.trans hb) (show (0 : ℝ) ≤ 1 / γ by positivity)
      have heq :
          (1 / γ) * (‖a_hat t - v_hat t‖ * (γ / l * |s t| * ‖Y (x t) t‖)) = l⁻¹ * |s t| * w := by
        dsimp [w]; field_simp [hγ.ne', hl.ne']
      linarith
    have hcross : (1 + l⁻¹) * |s t| * w ≤ θ * η * s t ^ 2 + (β * μ / γ) * w ^ 2 := by
      refine natMom_cross_bound (mul_pos hθ_pos hη) ?_
      dsimp [θ]; field_simp [hβ.ne', hη.ne', hμ_pos.ne', hγ.ne']
    have hN_split : (β * N t / γ) * ‖a_hat t - v_hat t‖ ^ 2 =
        (β / γ) * ‖a_hat t - v_hat t‖ ^ 2 + (β * μ / γ) * w ^ 2 := by dsimp [N, w]; ring
    have hε_eq : ε * η = η - θ * η := by dsimp [ε]; ring
    dsimp only [V', g]
    linarith
  obtain ⟨hV_le, hg_int, _⟩ :=
    lyapunov_nonneg_antitone_and_integrableOn (g := g) hV_nn hV_deriv
      hV'_cont hg_cont (fun t _ ↦ by dsimp [g]; positivity) hdec
  have hs_L2 : IntegrableOn (fun t ↦ s t ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul (mul_pos hε_pos hη) (hs_cont.pow 2)
      (fun _ _ ↦ sq_nonneg _)
      (fun t _ ↦ by dsimp [g]; linarith [show 0 ≤ (β / γ) * ‖a_hat t - v_hat t‖ ^ 2 by positivity])
      hg_int
  have hdiff_L2 : IntegrableOn (fun t ↦ ‖a_hat t - v_hat t‖ ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul (div_pos hβ hγ) ((ha_cont.sub hv_cont).norm.pow 2)
      (fun _ _ ↦ sq_nonneg _)
      (fun t _ ↦ by dsimp [g]; linarith [show 0 ≤ ε * η * s t ^ 2 by positivity])
      hg_int
  set B : ℝ :=
    max (Real.sqrt (2 * V 0)) (max (Real.sqrt (2 * γ * V 0 / l)) (Real.sqrt (2 * γ * V 0)))
  have hB_nn : 0 ≤ B := le_max_of_le_left (Real.sqrt_nonneg _)
  have hbd : ∀ t ≥ (0 : ℝ), |s t| ≤ B ∧ ‖v_hat t - a‖ ≤ B ∧ ‖a_hat t - v_hat t‖ ≤ B := fun t ht ↦ by
    have hVt := hV_le t ht
    have hD : 0 ≤ bregmanDivergence ψ a (v_hat t) :=
      (by positivity : 0 ≤ (l / 2) * ‖v_hat t - a‖ ^ 2).trans (hD_lb t)
    have hs2 : s t ^ 2 ≤ 2 * V 0 := by
      dsimp only [V] at hVt ⊢
      have : 0 ≤ (1 / γ) * bregmanDivergence ψ a (v_hat t) := by positivity
      have : 0 ≤ (1 / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2 := by positivity
      linarith
    have hv2 : ‖v_hat t - a‖ ^ 2 ≤ 2 * γ * V 0 / l := by
      have h1 : (1 / γ) * ((l / 2) * ‖v_hat t - a‖ ^ 2) ≤ V 0 := by
        have hmul := mul_le_mul_of_nonneg_left (hD_lb t) (show (0 : ℝ) ≤ 1 / γ by positivity)
        dsimp only [V] at hVt ⊢
        have : 0 ≤ (1 / 2 : ℝ) * s t ^ 2 := by positivity
        have : 0 ≤ (1 / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2 := by positivity
        linarith
      rw [le_div_iff₀ hl]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * γ)
      have h3 : (2 * γ) * ((1 / γ) * ((l / 2) * ‖v_hat t - a‖ ^ 2)) = l * ‖v_hat t - a‖ ^ 2 := by
        field_simp [hγ.ne']
      linarith
    have hd2 : ‖a_hat t - v_hat t‖ ^ 2 ≤ 2 * γ * V 0 := by
      have h1 : (1 / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2 ≤ V 0 := by
        dsimp only [V] at hVt ⊢
        have : 0 ≤ (1 / 2 : ℝ) * s t ^ 2 := by positivity
        have : 0 ≤ (1 / γ) * bregmanDivergence ψ a (v_hat t) := by positivity
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * γ)
      have h3 : (2 * γ) * ((1 / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2) = ‖a_hat t - v_hat t‖ ^ 2 := by
        field_simp [hγ.ne']
      linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt hs2).trans (le_max_left _ _)
    · rw [← Real.sqrt_sq (norm_nonneg _)]
      exact (Real.sqrt_le_sqrt hv2).trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [← Real.sqrt_sq (norm_nonneg _)]
      exact (Real.sqrt_le_sqrt hd2).trans ((le_max_right _ _).trans (le_max_right _ _))
  exact natMom_bootstrap_finish hη hsys hx_d hY_loc hs_deriv hB_nn hbd hs_L2 hdiff_L2

/-! ### 2. Mirror-Domain and Primal-Difference Natural Momentum Laws -/

/-- **Mirror-domain natural momentum law (sharp threshold)**:
with `IsSlidingSystem lam x x_d s`, bounded `x_d`, `IsRegressorLocallyBounded Y`,
`d/dt ∇ψ(v_hat) = -γ s Y(x, t)`,
`d/dt ∇ψ(a_hat) = β (1 + μ ‖Y(x, t)‖^2) (∇ψ(v_hat) - ∇ψ(a_hat))`,
`l`-strongly convex and `L`-smooth differentiable `ψ`, and `μ > γ * (l + L)^2 / (4 * β * η * l^3)`,
the Lyapunov function `V = (1/2) s^2 + (1/γ) (D_ψ(a, v_hat) + D_ψ(v_hat, a_hat))` satisfies
`V' ≤ -ε η s^2 - (l β / γ) ‖a_hat - v_hat‖^2`.
Hence `(s, v_hat, a_hat, x)` and `⟪Y(x, t), a_hat - a⟫` remain bounded, `s^2` and
`‖a_hat - v_hat‖^2` are integrable on `[0, ∞)`, `s(t) → 0`, and `x(t) - x_d(t) → 0`. -/
theorem natural_momentum_mirror_convergence
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    {x x_d : ℝ → EuclideanSpace ℝ (Fin (m + 1))}
    {s : ℝ → ℝ}
    {Y : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → EuclideanSpace ℝ (Fin p)}
    {a_hat a_hat' v_hat v_hat' : ℝ → EuclideanSpace ℝ (Fin p)}
    {a : EuclideanSpace ℝ (Fin p)} {lam l L η γ β μ B_d : ℝ}
    (hl : 0 < l) (hL : 0 ≤ L) (hη : 0 < η) (hγ : 0 < γ) (hβ : 0 < β)
    (hμ : γ * (l + L) ^ 2 / (4 * β * η * l ^ 3) < μ)
    (hsys : IsSlidingSystem lam x x_d s)
    (hx_d : ∀ t ≥ (0 : ℝ), ‖x_d t‖ ≤ B_d)
    (hY_loc : IsRegressorLocallyBounded Y)
    (hψ_sc : StrongConvexOn Set.univ l ψ)
    (hψ_diff : ∀ w, DifferentiableAt ℝ ψ w)
    (hψ_lip : ∀ u w, ‖gradient ψ u - gradient ψ w‖ ≤ L * ‖u - w‖)
    (hs_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt s (-η * s t + ⟪Y (x t) t, a_hat t - a⟫) t)
    (hv_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt v_hat (v_hat' t) t)
    (hv_law : ∀ t ≥ (0 : ℝ),
      HasDerivAt (fun r ↦ gradient ψ (v_hat r)) (-(γ * s t) • Y (x t) t) t)
    (ha_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt a_hat (a_hat' t) t)
    (ha_law : ∀ t ≥ (0 : ℝ), HasDerivAt (fun r ↦ gradient ψ (a_hat r))
      ((β * (1 + μ * ‖Y (x t) t‖ ^ 2)) • (gradient ψ (v_hat t) - gradient ψ (a_hat t))) t)
    (hY_cont : ContinuousOn (fun t ↦ Y (x t) t) (Ici (0 : ℝ)))
    (hv'_cont : ContinuousOn v_hat' (Ici (0 : ℝ))) :
    (∃ B_s ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |s t| ≤ B_s) ∧
    (∃ B_v ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖v_hat t‖ ≤ B_v) ∧
    (∃ B_a ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖a_hat t‖ ≤ B_a) ∧
    (∃ B_x ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ B_x) ∧
    (∃ B_f ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |⟪Y (x t) t, a_hat t - a⟫| ≤ B_f) ∧
    IntegrableOn (fun t ↦ s t ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ ‖a_hat t - v_hat t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    Tendsto s atTop (𝓝 0) ∧
    Tendsto (fun t ↦ x t - x_d t) atTop (𝓝 0) := by
  have hv'_bd : ∀ t ≥ (0 : ℝ), ‖v_hat' t‖ ≤ (γ / l) * |s t| * ‖Y (x t) t‖ := fun t ht ↦
    norm_v_hat_deriv_le hl hγ.le hψ_sc (fun τ ↦ hψ_diff (v_hat τ)) (hv_deriv t ht) (hv_law t ht)
  have hgrad_cont : Continuous (gradient ψ) := continuous_of_norm_sub_le hL hψ_lip
  obtain ⟨hμ_pos, hθ_pos, _, hε_pos⟩ :=
    threshold_ratio_margin (by positivity : 0 < γ * (l + L) ^ 2 / (4 * β * η * l ^ 3)) hμ
  set θ : ℝ := (γ * (l + L) ^ 2 / (4 * β * η * l ^ 3)) / μ
  set ε : ℝ := 1 - θ
  set N : ℝ → ℝ := fun t ↦ 1 + μ * ‖Y (x t) t‖ ^ 2
  set V : ℝ → ℝ := fun τ ↦
    (1 / 2 : ℝ) * s τ ^ 2 + (1 / γ) * bregmanDivergence ψ a (v_hat τ) +
      (1 / γ) * bregmanDivergence ψ (v_hat τ) (a_hat τ)
  set V' : ℝ → ℝ := fun t ↦
    -η * s t ^ 2 + s t * ⟪a_hat t - v_hat t, Y (x t) t⟫ +
      (1 / γ) * ⟪gradient ψ (v_hat t) - gradient ψ (a_hat t), v_hat' t⟫ -
      (β * N t / γ) * ⟪v_hat t - a_hat t, gradient ψ (v_hat t) - gradient ψ (a_hat t)⟫
  set g : ℝ → ℝ := fun t ↦ ε * η * s t ^ 2 + (l * β / γ) * ‖a_hat t - v_hat t‖ ^ 2
  have hD_lb : ∀ u w, (l / 2) * ‖u - w‖ ^ 2 ≤ bregmanDivergence ψ u w := fun u w ↦
    bregmanDivergence_ge_strongConvex hψ_sc (hψ_diff w) u
  have hV_nn : ∀ t ≥ (0 : ℝ), 0 ≤ V t := fun t _ ↦ natMom_two_bregman_nonneg hl hγ hD_lb t
  have hV_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt V (V' t) t := fun t ht ↦ by
    have h12 := natMom_s_breg_deriv_add hγ (fun τ ↦ hψ_diff (v_hat τ)) (hs_deriv t ht)
      (hv_deriv t ht) (hv_law t ht)
    have h3 := (hasDerivAt_bregmanDivergence_both (hψ_diff (v_hat t))
      (fun τ ↦ hψ_diff (a_hat τ)) (hv_deriv t ht) (ha_deriv t ht)
      (ha_law t ht)).const_mul (1 / γ)
    refine (h12.fun_add h3).congr_deriv ?_
    have hinner_neg : ⟪a_hat t - v_hat t, gradient ψ (v_hat t) - gradient ψ (a_hat t)⟫ =
        -⟪v_hat t - a_hat t, gradient ψ (v_hat t) - gradient ψ (a_hat t)⟫ := by
      rw [← neg_sub (v_hat t) (a_hat t), inner_neg_left]
    dsimp [V', N]
    rw [inner_smul_right, hinner_neg]
    ring
  obtain ⟨hs_cont, ha_cont, hv_cont, hN_cont, hg_cont⟩ :=
    natMom_cont_package (μ := μ) (c_s := ε * η) (c_d := l * β / γ)
      hs_deriv ha_deriv hv_deriv hY_cont
  have hgrad_diff_cont : ContinuousOn
      (fun t ↦ gradient ψ (v_hat t) - gradient ψ (a_hat t)) (Ici (0 : ℝ)) :=
    (hgrad_cont.comp_continuousOn hv_cont).sub (hgrad_cont.comp_continuousOn ha_cont)
  have hV'_cont : ContinuousOn V' (Ici (0 : ℝ)) :=
    (((continuousOn_const.mul (hs_cont.pow 2)).add
      (hs_cont.mul ((ha_cont.sub hv_cont).inner hY_cont))).add
      (continuousOn_const.mul (hgrad_diff_cont.inner hv'_cont))).sub
      (((continuousOn_const.mul hN_cont).div_const γ).mul
        ((hv_cont.sub ha_cont).inner hgrad_diff_cont))
  have hdec : ∀ t ≥ (0 : ℝ), V' t ≤ -g t := fun t ht ↦ by
    set w := ‖a_hat t - v_hat t‖ * ‖Y (x t) t‖
    have h1 : s t * ⟪a_hat t - v_hat t, Y (x t) t⟫ ≤ |s t| * w := natMom_s_inner_le
    have h2 : (1 / γ) * ⟪gradient ψ (v_hat t) - gradient ψ (a_hat t), v_hat' t⟫ ≤
        (L / l) * |s t| * w := natMom_grad_v'_le hl hL hγ hψ_lip (hv'_bd t ht)
    have hmono : l * ‖a_hat t - v_hat t‖ ^ 2 ≤
        ⟪v_hat t - a_hat t, gradient ψ (v_hat t) - gradient ψ (a_hat t)⟫ := by
      have hm := gradient_strong_monotone_of_strongConvexOn hψ_sc
        (hψ_diff (v_hat t)) (hψ_diff (a_hat t))
      rw [norm_sub_rev (v_hat t) (a_hat t), real_inner_comm] at hm
      exact hm
    have hN_nn : 0 ≤ β * N t / γ := by dsimp [N]; positivity
    have hmono_mul := mul_le_mul_of_nonneg_left hmono hN_nn
    have hcross : ((l + L) / l) * |s t| * w ≤
        θ * η * s t ^ 2 + (l * β * μ / γ) * w ^ 2 := by
      refine natMom_cross_bound (mul_pos hθ_pos hη) ?_
      dsimp [θ]; field_simp [hβ.ne', hη.ne', hl.ne', hμ_pos.ne', hγ.ne']
    have hN_split : (β * N t / γ) * (l * ‖a_hat t - v_hat t‖ ^ 2) =
        (l * β / γ) * ‖a_hat t - v_hat t‖ ^ 2 + (l * β * μ / γ) * w ^ 2 := by
      dsimp [N, w]; ring
    have hsum_coeff : (1 + L / l) * |s t| * w = ((l + L) / l) * |s t| * w := by
      have h1L : 1 + L / l = (l + L) / l := by field_simp [hl.ne']
      rw [h1L]
    have hε_eq : ε * η = η - θ * η := by dsimp [ε]; ring
    dsimp only [V', g]
    linarith [h1, h2, hmono_mul, hcross, hN_split, hsum_coeff, hε_eq,
      show |s t| * w + L / l * |s t| * w = (1 + L / l) * |s t| * w by ring]
  obtain ⟨hV_le, hg_int, _⟩ :=
    lyapunov_nonneg_antitone_and_integrableOn (g := g) hV_nn hV_deriv
      hV'_cont hg_cont (fun t _ ↦ by dsimp [g]; positivity) hdec
  exact natMom_two_bregman_finish hl hη hγ (by positivity : 0 < l * β / γ) hε_pos hsys hx_d hY_loc
    hψ_sc hψ_diff hs_deriv hs_cont ha_cont hv_cont hg_int hV_le
    (fun t _ ↦ by
      dsimp [g, ε]; linarith [show 0 ≤ (l * β / γ) * ‖a_hat t - v_hat t‖ ^ 2 by positivity])
    (fun t _ ↦ by dsimp [g]; linarith [show 0 ≤ ε * η * s t ^ 2 by positivity])

/-- **Primal-difference natural momentum law (sharp threshold)**:
with `IsSlidingSystem lam x x_d s`, bounded `x_d`, `IsRegressorLocallyBounded Y`,
`d/dt ∇ψ(v_hat) = -γ s Y(x, t)`, `d/dt ∇ψ(a_hat) = β (1 + μ ‖Y(x, t)‖^2) (v_hat - a_hat)`,
`l`-strongly convex and `L`-smooth differentiable `ψ`, and `μ > γ * (l + L)^2 / (4 * β * η * l^2)`,
the Lyapunov function `V = (1/2) s^2 + (1/γ) (D_ψ(a, v_hat) + D_ψ(v_hat, a_hat))` satisfies
`V' ≤ -ε η s^2 - (β / γ) ‖a_hat - v_hat‖^2`.
Hence `(s, v_hat, a_hat, x)` and `⟪Y(x, t), a_hat - a⟫` remain bounded, `s^2` and
`‖a_hat - v_hat‖^2` are integrable on `[0, ∞)`, `s(t) → 0`, and `x(t) - x_d(t) → 0`. -/
theorem natural_momentum_primal_convergence
    {ψ : EuclideanSpace ℝ (Fin p) → ℝ}
    {x x_d : ℝ → EuclideanSpace ℝ (Fin (m + 1))}
    {s : ℝ → ℝ}
    {Y : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → EuclideanSpace ℝ (Fin p)}
    {a_hat a_hat' v_hat v_hat' : ℝ → EuclideanSpace ℝ (Fin p)}
    {a : EuclideanSpace ℝ (Fin p)} {lam l L η γ β μ B_d : ℝ}
    (hl : 0 < l) (hL : 0 ≤ L) (hη : 0 < η) (hγ : 0 < γ) (hβ : 0 < β)
    (hμ : γ * (l + L) ^ 2 / (4 * β * η * l ^ 2) < μ)
    (hsys : IsSlidingSystem lam x x_d s)
    (hx_d : ∀ t ≥ (0 : ℝ), ‖x_d t‖ ≤ B_d)
    (hY_loc : IsRegressorLocallyBounded Y)
    (hψ_sc : StrongConvexOn Set.univ l ψ)
    (hψ_diff : ∀ w, DifferentiableAt ℝ ψ w)
    (hψ_lip : ∀ u w, ‖gradient ψ u - gradient ψ w‖ ≤ L * ‖u - w‖)
    (hs_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt s (-η * s t + ⟪Y (x t) t, a_hat t - a⟫) t)
    (hv_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt v_hat (v_hat' t) t)
    (hv_law : ∀ t ≥ (0 : ℝ),
      HasDerivAt (fun r ↦ gradient ψ (v_hat r)) (-(γ * s t) • Y (x t) t) t)
    (ha_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt a_hat (a_hat' t) t)
    (ha_law : ∀ t ≥ (0 : ℝ), HasDerivAt (fun r ↦ gradient ψ (a_hat r))
      ((β * (1 + μ * ‖Y (x t) t‖ ^ 2)) • (v_hat t - a_hat t)) t)
    (hY_cont : ContinuousOn (fun t ↦ Y (x t) t) (Ici (0 : ℝ)))
    (hv'_cont : ContinuousOn v_hat' (Ici (0 : ℝ))) :
    (∃ B_s ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |s t| ≤ B_s) ∧
    (∃ B_v ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖v_hat t‖ ≤ B_v) ∧
    (∃ B_a ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖a_hat t‖ ≤ B_a) ∧
    (∃ B_x ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ B_x) ∧
    (∃ B_f ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |⟪Y (x t) t, a_hat t - a⟫| ≤ B_f) ∧
    IntegrableOn (fun t ↦ s t ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ ‖a_hat t - v_hat t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    Tendsto s atTop (𝓝 0) ∧
    Tendsto (fun t ↦ x t - x_d t) atTop (𝓝 0) := by
  have hv'_bd : ∀ t ≥ (0 : ℝ), ‖v_hat' t‖ ≤ (γ / l) * |s t| * ‖Y (x t) t‖ := fun t ht ↦
    norm_v_hat_deriv_le hl hγ.le hψ_sc (fun τ ↦ hψ_diff (v_hat τ)) (hv_deriv t ht) (hv_law t ht)
  have hgrad_cont : Continuous (gradient ψ) := continuous_of_norm_sub_le hL hψ_lip
  obtain ⟨hμ_pos, hθ_pos, _, hε_pos⟩ :=
    threshold_ratio_margin (by positivity : 0 < γ * (l + L) ^ 2 / (4 * β * η * l ^ 2)) hμ
  set θ : ℝ := (γ * (l + L) ^ 2 / (4 * β * η * l ^ 2)) / μ
  set ε : ℝ := 1 - θ
  set N : ℝ → ℝ := fun t ↦ 1 + μ * ‖Y (x t) t‖ ^ 2
  set V : ℝ → ℝ := fun τ ↦
    (1 / 2 : ℝ) * s τ ^ 2 + (1 / γ) * bregmanDivergence ψ a (v_hat τ) +
      (1 / γ) * bregmanDivergence ψ (v_hat τ) (a_hat τ)
  set V' : ℝ → ℝ := fun t ↦
    -η * s t ^ 2 + s t * ⟪a_hat t - v_hat t, Y (x t) t⟫ +
      (1 / γ) * ⟪gradient ψ (v_hat t) - gradient ψ (a_hat t), v_hat' t⟫ -
      (β * N t / γ) * ‖a_hat t - v_hat t‖ ^ 2
  set g : ℝ → ℝ := fun t ↦ ε * η * s t ^ 2 + (β / γ) * ‖a_hat t - v_hat t‖ ^ 2
  have hD_lb : ∀ u w, (l / 2) * ‖u - w‖ ^ 2 ≤ bregmanDivergence ψ u w := fun u w ↦
    bregmanDivergence_ge_strongConvex hψ_sc (hψ_diff w) u
  have hV_nn : ∀ t ≥ (0 : ℝ), 0 ≤ V t := fun t _ ↦ natMom_two_bregman_nonneg hl hγ hD_lb t
  have hV_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt V (V' t) t := fun t ht ↦ by
    have h12 := natMom_s_breg_deriv_add hγ (fun τ ↦ hψ_diff (v_hat τ)) (hs_deriv t ht)
      (hv_deriv t ht) (hv_law t ht)
    have h3 := (hasDerivAt_bregmanDivergence_both (hψ_diff (v_hat t))
      (fun τ ↦ hψ_diff (a_hat τ)) (hv_deriv t ht) (ha_deriv t ht)
      (ha_law t ht)).const_mul (1 / γ)
    refine (h12.fun_add h3).congr_deriv ?_
    have hneg_va : v_hat t - a_hat t = -(a_hat t - v_hat t) := by abel
    rw [inner_smul_right, hneg_va, inner_neg_right, real_inner_self_eq_norm_sq]
    dsimp [V', N]
    ring
  obtain ⟨hs_cont, ha_cont, hv_cont, hN_cont, hg_cont⟩ :=
    natMom_cont_package (μ := μ) (c_s := ε * η) (c_d := β / γ) hs_deriv ha_deriv hv_deriv hY_cont
  have hgrad_diff_cont : ContinuousOn
      (fun t ↦ gradient ψ (v_hat t) - gradient ψ (a_hat t)) (Ici (0 : ℝ)) :=
    (hgrad_cont.comp_continuousOn hv_cont).sub (hgrad_cont.comp_continuousOn ha_cont)
  have hV'_cont : ContinuousOn V' (Ici (0 : ℝ)) :=
    (((continuousOn_const.mul (hs_cont.pow 2)).add
      (hs_cont.mul ((ha_cont.sub hv_cont).inner hY_cont))).add
      (continuousOn_const.mul (hgrad_diff_cont.inner hv'_cont))).sub
      (((continuousOn_const.mul hN_cont).div_const γ).mul ((ha_cont.sub hv_cont).norm.pow 2))
  have hdec : ∀ t ≥ (0 : ℝ), V' t ≤ -g t := fun t ht ↦ by
    set w := ‖a_hat t - v_hat t‖ * ‖Y (x t) t‖
    have h1 : s t * ⟪a_hat t - v_hat t, Y (x t) t⟫ ≤ |s t| * w := natMom_s_inner_le
    have h2 : (1 / γ) * ⟪gradient ψ (v_hat t) - gradient ψ (a_hat t), v_hat' t⟫ ≤
        (L / l) * |s t| * w := natMom_grad_v'_le hl hL hγ hψ_lip (hv'_bd t ht)
    have hcross : ((l + L) / l) * |s t| * w ≤ θ * η * s t ^ 2 + (β * μ / γ) * w ^ 2 := by
      refine natMom_cross_bound (mul_pos hθ_pos hη) ?_
      dsimp [θ]; field_simp [hβ.ne', hη.ne', hl.ne', hμ_pos.ne', hγ.ne']
    have hN_split : (β * N t / γ) * ‖a_hat t - v_hat t‖ ^ 2 =
        (β / γ) * ‖a_hat t - v_hat t‖ ^ 2 + (β * μ / γ) * w ^ 2 := by dsimp [N, w]; ring
    have hsum_coeff : (1 + L / l) * |s t| * w = ((l + L) / l) * |s t| * w := by
      have h1L : 1 + L / l = (l + L) / l := by field_simp [hl.ne']
      rw [h1L]
    have hε_eq : ε * η = η - θ * η := by dsimp [ε]; ring
    dsimp only [V', g]
    linarith [h1, h2, hcross, hN_split, hsum_coeff, hε_eq,
      show |s t| * w + L / l * |s t| * w = (1 + L / l) * |s t| * w by ring]
  obtain ⟨hV_le, hg_int, _⟩ :=
    lyapunov_nonneg_antitone_and_integrableOn (g := g) hV_nn hV_deriv
      hV'_cont hg_cont (fun t _ ↦ by dsimp [g]; positivity) hdec
  exact natMom_two_bregman_finish hl hη hγ (div_pos hβ hγ) hε_pos hsys hx_d hY_loc hψ_sc hψ_diff
    hs_deriv hs_cont ha_cont hv_cont hg_int hV_le
    (fun t _ ↦ by
      dsimp [g, ε]; linarith [show 0 ≤ (β / γ) * ‖a_hat t - v_hat t‖ ^ 2 by positivity])
    (fun t _ ↦ by dsimp [g]; linarith [show 0 ≤ ε * η * s t ^ 2 by positivity])

/-! ### 3. Closed-Loop ODE Counterexample and Anisotropic Non-Euclidean Witness -/

private lemma exp_cos_not_tendsto_zero {α ω : ℝ} (hα : 0 ≤ α) (hω : 0 < ω) :
    ¬ Tendsto (fun t ↦ Real.exp (α * t) * Real.cos (ω * t)) atTop (𝓝 0) := by
  intro hlim
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hlim (1 / 2 : ℝ) (by norm_num)
  obtain ⟨k : ℕ, hk⟩ := exists_nat_gt (T * ω / (2 * Real.pi))
  let t_k : ℝ := (2 * (k : ℝ) * Real.pi) / ω
  have htk_ge : T ≤ t_k := by
    have h1 : T * ω < 2 * (k : ℝ) * Real.pi := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hk
      linarith
    exact ((lt_div_iff₀ hω).mpr h1).le
  have htk_nn : 0 ≤ t_k := div_nonneg (by positivity) hω.le
  have hcos_tk : Real.cos (ω * t_k) = 1 := by
    have heq : ω * t_k = (k : ℝ) * (2 * Real.pi) := by dsimp [t_k]; field_simp [hω.ne']
    rw [heq]; exact Real.cos_nat_mul_two_pi k
  have hs_tk : 1 ≤ Real.exp (α * t_k) * Real.cos (ω * t_k) := by
    rw [hcos_tk, mul_one, Real.one_le_exp_iff]
    exact mul_nonneg hα htk_nn
  have hdist := hT t_k htk_ge
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  linarith

private lemma isSlidingSystem_fin1_zero_xd (s : ℝ → ℝ) :
    IsSlidingSystem (m := 0) (1 : ℝ)
      (fun t ↦ s t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (fun _ ↦ 0) s := by
  rw [isSlidingSystem_iff]
  refine ⟨zero_lt_one, fun k ↦ Fin.elim0 k, fun t _ ↦ ?_⟩
  simp

/-- **Closed-loop ODE sharpness counterexample for the Remark 8.1 natural momentum laws**:
on `EuclideanSpace ℝ (Fin 1)` with first-order sliding system `IsSlidingSystem 1 x 0 s`, genuine
strongly convex and smooth potential `ψ(θ) = (1/2) ‖θ‖^2` (`l = L = 1`, `gradient ψ = id`),
`a = 0`, constant locally bounded regressor `Y(x, t) = (5)`, `η = 1`, `β = 1`,
`γ = 672 / 3125 < 1`, and `μ = 2 / 25` (`1 + μ ‖Y‖^2 = 3`), the weaker threshold
`γ * (l + γ * L)^2 / (4 * β * η * l^3) < μ` holds strictly (`2422091112 / 30517578125 < 2 / 25`).
Yet the closed-loop trajectory `s(t) = e^{t/10} cos(ω t)` with `ω = √(383 / 100)` satisfies every
closed-loop hypothesis identically on `[0, ∞)` while oscillating with exponentially growing
amplitude (`¬ Tendsto s atTop (𝓝 0)`), showing the `(l + L)^2` factor in
`natural_momentum_mirror_convergence` and `natural_momentum_primal_convergence` cannot be reduced
to `(l + γ * L)^2` when `0 < γ < 1`. -/
theorem natural_momentum_prop7_2_counterexample :
    ∃ (ψ : EuclideanSpace ℝ (Fin 1) → ℝ)
      (x x_d : ℝ → EuclideanSpace ℝ (Fin 1))
      (s : ℝ → ℝ)
      (Y : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (a_hat a_hat' v_hat v_hat' : ℝ → EuclideanSpace ℝ (Fin 1))
      (a : EuclideanSpace ℝ (Fin 1)) (lam l L η γ β μ B_d : ℝ),
      0 < l ∧ l ≤ L ∧ 0 < η ∧ 0 < γ ∧ γ < 1 ∧ 0 < β ∧
      γ * (l + γ * L) ^ 2 / (4 * β * η * l ^ 3) < μ ∧
      IsSlidingSystem lam x x_d s ∧
      (∀ t ≥ (0 : ℝ), ‖x_d t‖ ≤ B_d) ∧
      IsRegressorLocallyBounded Y ∧
      StrongConvexOn Set.univ l ψ ∧
      (∀ w, DifferentiableAt ℝ ψ w) ∧
      (∀ u w, ‖gradient ψ u - gradient ψ w‖ ≤ L * ‖u - w‖) ∧
      (∀ t ≥ (0 : ℝ), HasDerivAt s (-η * s t + ⟪Y (x t) t, a_hat t - a⟫) t) ∧
      (∀ t ≥ (0 : ℝ), HasDerivAt v_hat (v_hat' t) t) ∧
      (∀ t ≥ (0 : ℝ),
        HasDerivAt (fun r ↦ gradient ψ (v_hat r)) (-(γ * s t) • Y (x t) t) t) ∧
      (∀ t ≥ (0 : ℝ), HasDerivAt a_hat (a_hat' t) t) ∧
      (∀ t ≥ (0 : ℝ), HasDerivAt (fun r ↦ gradient ψ (a_hat r))
        ((β * (1 + μ * ‖Y (x t) t‖ ^ 2)) • (gradient ψ (v_hat t) - gradient ψ (a_hat t))) t) ∧
      (∀ t ≥ (0 : ℝ), HasDerivAt (fun r ↦ gradient ψ (a_hat r))
        ((β * (1 + μ * ‖Y (x t) t‖ ^ 2)) • (v_hat t - a_hat t)) t) ∧
      ContinuousOn (fun t ↦ Y (x t) t) (Ici (0 : ℝ)) ∧
      ContinuousOn v_hat' (Ici (0 : ℝ)) ∧
      ¬ Tendsto s atTop (𝓝 0) := by
  let ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let ω : ℝ := Real.sqrt (383 / 100)
  have hω_sq : ω ^ 2 = 383 / 100 := Real.sq_sqrt (by norm_num)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by norm_num)
  let c_fun : ℝ → ℝ := fun t ↦ Real.exp ((1 / 10 : ℝ) * t) * Real.cos (ω * t)
  let s_fun : ℝ → ℝ := fun t ↦ Real.exp ((1 / 10 : ℝ) * t) * Real.sin (ω * t)
  let s : ℝ → ℝ := c_fun
  let s' : ℝ → ℝ := fun t ↦ (1 / 10 : ℝ) * c_fun t - ω * s_fun t
  let s'' : ℝ → ℝ := fun t ↦ ((1 / 100 : ℝ) - ω ^ 2) * c_fun t - ((1 / 5 : ℝ) * ω) * s_fun t
  let s''' : ℝ → ℝ := fun t ↦
    ((1 / 1000 : ℝ) - (3 / 10 : ℝ) * ω ^ 2) * c_fun t -
      (((3 / 100 : ℝ) * ω - ω ^ 3)) * s_fun t
  let a0 : ℝ → ℝ := fun t ↦ (1 / 5 : ℝ) * (s' t + s t)
  let a0' : ℝ → ℝ := fun t ↦ (1 / 5 : ℝ) * (s'' t + s' t)
  let v0 : ℝ → ℝ := fun t ↦ a0 t + (1 / 3 : ℝ) * a0' t
  let v0' : ℝ → ℝ := fun t ↦ a0' t + (1 / 3 : ℝ) * ((1 / 5 : ℝ) * (s''' t + s'' t))
  let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ s t • e₀
  let x_d : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let Y : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ (5 : ℝ) • e₀
  let a_hat : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ a0 t • e₀
  let a_hat' : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ a0' t • e₀
  let v_hat : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ v0 t • e₀
  let v_hat' : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ v0' t • e₀
  have hc_deriv : ∀ t : ℝ, HasDerivAt c_fun (s' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun r ↦ Real.exp ((1 / 10 : ℝ) * r))
        (Real.exp ((1 / 10 : ℝ) * t) * (1 / 10 : ℝ)) t := by
      simpa using ((hasDerivAt_id t).const_mul (1 / 10 : ℝ)).exp
    have h2 : HasDerivAt (fun r ↦ Real.cos (ω * r)) (-Real.sin (ω * t) * ω) t := by
      simpa using ((hasDerivAt_id t).const_mul ω).cos
    refine (h1.mul h2).congr_deriv ?_; dsimp [s', c_fun, s_fun]; ring
  have hs_f_deriv : ∀ t : ℝ, HasDerivAt s_fun ((1 / 10 : ℝ) * s_fun t + ω * c_fun t) t :=
    fun t ↦ by
      have h1 : HasDerivAt (fun r ↦ Real.exp ((1 / 10 : ℝ) * r))
          (Real.exp ((1 / 10 : ℝ) * t) * (1 / 10 : ℝ)) t := by
        simpa using ((hasDerivAt_id t).const_mul (1 / 10 : ℝ)).exp
      have h2 : HasDerivAt (fun r ↦ Real.sin (ω * r)) (Real.cos (ω * t) * ω) t := by
        simpa using ((hasDerivAt_id t).const_mul ω).sin
      refine (h1.mul h2).congr_deriv ?_; dsimp [c_fun, s_fun]; ring
  have hs'_deriv : ∀ t : ℝ, HasDerivAt s' (s'' t) t := fun t ↦
    (((hc_deriv t).const_mul (1 / 10 : ℝ)).sub ((hs_f_deriv t).const_mul ω)).congr_deriv
      (by dsimp [s', s'']; ring)
  have hs''_deriv : ∀ t : ℝ, HasDerivAt s'' (s''' t) t := fun t ↦
    (((hc_deriv t).const_mul ((1 / 100 : ℝ) - ω ^ 2)).sub
      ((hs_f_deriv t).const_mul ((1 / 5 : ℝ) * ω))).congr_deriv (by dsimp [s'', s''']; ring)
  have hv0'_eq : ∀ t : ℝ, v0' t = -(672 / 3125 : ℝ) * (5 * s t) := fun t ↦ by
    have hchar : s''' t + 4 * s'' t + 3 * s' t + (2016 / 125 : ℝ) * s t = 0 := by
      have hω3 : ω ^ 3 = ω * ω ^ 2 := by ring
      dsimp [s, s', s'', s''']; rw [hω3, hω_sq]; ring
    dsimp [v0', a0', s]; linarith
  have hψ_grad_at : ∀ θ : EuclideanSpace ℝ (Fin 1), HasGradientAt ψ θ θ := fun θ ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hasFDerivAt_half_norm_sq θ).congr_fderiv ?_
    ext w; rw [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  have hψ_grad : gradient ψ = id := funext fun θ ↦ (hψ_grad_at θ).gradient
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hY_loc : IsRegressorLocallyBounded Y := by
    rw [isRegressorLocallyBounded_iff]
    exact fun _ _ ↦ ⟨5, by norm_num, fun _ _ _ _ ↦ by simp [Y, norm_smul, he₀_norm]⟩
  have hv_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt v_hat (v_hat' t) t := fun t _ ↦
    ((((hs'_deriv t).fun_add (hc_deriv t)).const_mul (1 / 5 : ℝ)).fun_add
      ((((hs''_deriv t).fun_add (hs'_deriv t)).const_mul (1 / 5 : ℝ)).const_mul
        (1 / 3 : ℝ))).smul_const e₀
  have ha_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt a_hat (a_hat' t) t := fun t _ ↦
    (((hs'_deriv t).fun_add (hc_deriv t)).const_mul (1 / 5 : ℝ)).smul_const e₀
  have hs_ode : ∀ t ≥ (0 : ℝ), HasDerivAt s (-(1 : ℝ) * s t + ⟪Y (x t) t, a_hat t - 0⟫) t :=
    fun t _ ↦ (hc_deriv t).congr_deriv <| by
      have hinner : ⟪Y (x t) t, a_hat t - 0⟫ = 5 * a0 t := by
        rw [sub_zero, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm]
        simp
      rw [hinner]; dsimp [a0, s]; ring
  have hv_ode : ∀ t ≥ (0 : ℝ),
      HasDerivAt (fun r ↦ gradient ψ (v_hat r)) (-((672 / 3125 : ℝ) * s t) • Y (x t) t) t :=
    fun t ht ↦ by
      rw [hψ_grad]; refine (hv_deriv t ht).congr_deriv ?_
      dsimp [v_hat', Y]; rw [hv0'_eq t, smul_smul]; congr 1; ring
  have ha_ode : ∀ t ≥ (0 : ℝ), HasDerivAt (fun r ↦ gradient ψ (a_hat r))
      (((1 : ℝ) * (1 + (2 / 25 : ℝ) * ‖Y (x t) t‖ ^ 2)) • (v_hat t - a_hat t)) t := fun t ht ↦ by
    rw [hψ_grad]; refine (ha_deriv t ht).congr_deriv ?_
    have hcoeff : (1 : ℝ) * (1 + (2 / 25 : ℝ) * ‖Y (x t) t‖ ^ 2) = 3 := by
      simp [Y, norm_smul, he₀_norm]; norm_num
    rw [hcoeff]; dsimp [a_hat', v_hat, a_hat, v0]; rw [← sub_smul, smul_smul]; congr 1; ring
  have hv'_cont : ContinuousOn v_hat' (Ici (0 : ℝ)) := by
    have hv0'_c : Continuous v0' := by
      have : v0' = fun t ↦ -(672 / 3125 : ℝ) * (5 * c_fun t) := funext hv0'_eq
      rw [this]; fun_prop
    exact (hv0'_c.smul continuous_const).continuousOn
  exact ⟨ψ, x, x_d, s, Y, a_hat, a_hat', v_hat, v_hat', 0, 1, 1, 1, 1, 672 / 3125, 1, 2 / 25, 0,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    isSlidingSystem_fin1_zero_xd s, fun _ _ ↦ by simp [x_d], hY_loc,
    half_norm_sq_strongConvexOn, fun w ↦ (hψ_grad_at w).differentiableAt,
    fun u w ↦ by rw [hψ_grad, id, id, one_mul], hs_ode, hv_deriv, hv_ode, ha_deriv,
    fun t ht ↦ by simpa [hψ_grad] using ha_ode t ht, ha_ode, continuousOn_const, hv'_cont,
    exp_cos_not_tendsto_zero (by norm_num) hω_pos⟩

private noncomputable def anisoPsi (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (θ 0) ^ 2 + (θ 1) ^ 2

private lemma fin2_norm_sq_eq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp [sq]

private lemma hasGradientAt_anisoPsi (θ : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt anisoPsi
      ((θ 0) • EuclideanSpace.single 0 (1 : ℝ) + (2 * θ 1) • EuclideanSpace.single 1 (1 : ℝ))
      θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have h0 := ((p₀.hasFDerivAt (x := θ)).pow 2).const_mul (1 / 2 : ℝ)
  have h1 := (p₁.hasFDerivAt (x := θ)).pow 2
  refine (h0.add h1).congr_fderiv ?_
  ext w
  rw [InnerProductSpace.toDual_apply_apply]
  simp [p₀, p₁, PiLp.inner_apply, Fin.sum_univ_two]
  ring

private lemma strongConvexOn_anisoPsi : StrongConvexOn Set.univ (1 : ℝ) anisoPsi := by
  refine ⟨convex_univ, fun u _ v _ α β hα hβ hαβ ↦ ?_⟩
  dsimp only [anisoPsi]
  rw [smul_eq_mul, smul_eq_mul, fin2_norm_sq_eq (u - v)]
  have hβ_eq : β = 1 - α := by linarith
  have hc0 : (α • u + β • v) 0 = α * u 0 + (1 - α) * v 0 := by simp [hβ_eq]
  have hc1 : (α • u + β • v) 1 = α * u 1 + (1 - α) * v 1 := by simp [hβ_eq]
  have hd0 : (u - v) 0 = u 0 - v 0 := rfl
  have hd1 : (u - v) 1 = u 1 - v 1 := rfl
  rw [hc0, hc1, hd0, hd1, hβ_eq]
  have hid : α * ((1 / 2 : ℝ) * (u 0) ^ 2 + (u 1) ^ 2) +
      (1 - α) * ((1 / 2 : ℝ) * (v 0) ^ 2 + (v 1) ^ 2) -
      ((1 / 2 : ℝ) * (α * u 0 + (1 - α) * v 0) ^ 2 + (α * u 1 + (1 - α) * v 1) ^ 2) -
      α * (1 - α) * ((1 / 2 : ℝ) * 1 * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2)) =
      (1 / 2 : ℝ) * (α * (1 - α)) * (u 1 - v 1) ^ 2 := by ring
  have hnn : 0 ≤ (1 / 2 : ℝ) * (α * (1 - α)) * (u 1 - v 1) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hα (by linarith))) (sq_nonneg _)
  linarith

private lemma norm_gradient_anisoPsi_sub_le (u w : EuclideanSpace ℝ (Fin 2)) :
    ‖gradient anisoPsi u - gradient anisoPsi w‖ ≤ 2 * ‖u - w‖ := by
  have hgu := (hasGradientAt_anisoPsi u).gradient
  have hgw := (hasGradientAt_anisoPsi w).gradient
  set d : EuclideanSpace ℝ (Fin 2) := gradient anisoPsi u - gradient anisoPsi w
  have hd0 : d 0 = u 0 - w 0 := by simp [d, hgu, hgw]
  have hd1 : d 1 = 2 * (u 1 - w 1) := by simp [d, hgu, hgw]; ring
  have hsq : ‖d‖ ^ 2 ≤ (2 * ‖u - w‖) ^ 2 := by
    rw [fin2_norm_sq_eq d, mul_pow, fin2_norm_sq_eq (u - w), hd0, hd1]
    have hsub0 : (u - w) 0 = u 0 - w 0 := rfl
    have hsub1 : (u - w) 1 = u 1 - w 1 := rfl
    rw [hsub0, hsub1]
    nlinarith [sq_nonneg (u 0 - w 0)]
  rw [← Real.sqrt_sq (norm_nonneg d), ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * ‖u - w‖)]
  exact Real.sqrt_le_sqrt hsq

/-- **Active non-Euclidean anisotropic witness for natural momentum (`p = 2`, `l = 1 < L = 2`)**:
instantiates every hypothesis of `natural_momentum_mirror_convergence` on a coupled trajectory
with genuinely anisotropic potential `ψ(θ) = (1/2) (θ 0)^2 + (θ 1)^2` (`0 < l = 1 < L = 2`,
`gradient ψ a ≠ a`), true parameter `a = (1, 1)`, constant locally bounded regressor
`Y(x, t) = (0, 1)`, `x_d(t) = 0`, `x(t) = (e^{-t}, 0)` (`IsSlidingSystem 1 x x_d s`),
`a_hat(t) = (1, 1 + e^{-t})`, `v_hat(t) = (1, 1 + (2/3) e^{-t})` (`a_hat 0 ≠ v_hat 0`),
`η = 2`, `γ = 4 / 3`, `β = 1`, and `μ = 2` (exceeding
`γ * (l + L)^2 / (4 * β * η * l^3) = 3 / 2`), verifying non-vacuity and proving `s(t) → 0` and
`x(t) - x_d(t) → 0`. -/
theorem natural_momentum_witness :
    ∃ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (x x_d : ℝ → EuclideanSpace ℝ (Fin 1))
      (s : ℝ → ℝ)
      (Y : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 2))
      (a_hat a_hat' v_hat v_hat' : ℝ → EuclideanSpace ℝ (Fin 2))
      (a : EuclideanSpace ℝ (Fin 2)) (lam l L η γ β μ B_d : ℝ),
      0 < l ∧ l < L ∧ 0 < η ∧ 0 < γ ∧ 0 < β ∧
      γ * (l + L) ^ 2 / (4 * β * η * l ^ 3) < μ ∧
      IsSlidingSystem lam x x_d s ∧
      (∀ t ≥ (0 : ℝ), ‖x_d t‖ ≤ B_d) ∧
      IsRegressorLocallyBounded Y ∧
      StrongConvexOn Set.univ l ψ ∧
      (∀ w, DifferentiableAt ℝ ψ w) ∧
      (∀ u w, ‖gradient ψ u - gradient ψ w‖ ≤ L * ‖u - w‖) ∧
      gradient ψ a ≠ a ∧
      a_hat 0 ≠ v_hat 0 ∧
      (∀ t ≥ (0 : ℝ), HasDerivAt s (-η * s t + ⟪Y (x t) t, a_hat t - a⟫) t) ∧
      (∀ t ≥ (0 : ℝ), HasDerivAt v_hat (v_hat' t) t) ∧
      (∀ t ≥ (0 : ℝ),
        HasDerivAt (fun r ↦ gradient ψ (v_hat r)) (-(γ * s t) • Y (x t) t) t) ∧
      (∀ t ≥ (0 : ℝ), HasDerivAt a_hat (a_hat' t) t) ∧
      (∀ t ≥ (0 : ℝ), HasDerivAt (fun r ↦ gradient ψ (a_hat r))
        ((β * (1 + μ * ‖Y (x t) t‖ ^ 2)) • (gradient ψ (v_hat t) - gradient ψ (a_hat t))) t) ∧
      ContinuousOn (fun t ↦ Y (x t) t) (Ici (0 : ℝ)) ∧
      ContinuousOn v_hat' (Ici (0 : ℝ)) ∧
      Tendsto s atTop (𝓝 0) ∧
      Tendsto (fun t ↦ x t - x_d t) atTop (𝓝 0) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let e_x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let a : EuclideanSpace ℝ (Fin 2) := e₀ + e₁
  let s : ℝ → ℝ := fun t ↦ Real.exp (-t)
  let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ s t • e_x
  let x_d : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let Y : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ e₁
  let a_hat : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ e₀ + (1 + Real.exp (-t)) • e₁
  let a_hat' : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (-Real.exp (-t)) • e₁
  let v_hat : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ e₀ + (1 + (2 / 3 : ℝ) * Real.exp (-t)) • e₁
  let v_hat' : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ (-(2 / 3 : ℝ) * Real.exp (-t)) • e₁
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have hY_loc : IsRegressorLocallyBounded Y := by
    rw [isRegressorLocallyBounded_iff]
    exact fun _ _ ↦ ⟨1, zero_le_one, fun _ _ _ _ ↦ by simp [Y, he₁_norm]⟩
  have hs_exp_deriv : ∀ t : ℝ, HasDerivAt s (-Real.exp (-t)) t := fun t ↦ by
    simpa using (hasDerivAt_id t).neg.exp
  have hs_ode : ∀ t ≥ (0 : ℝ), HasDerivAt s (-2 * s t + ⟪Y (x t) t, a_hat t - a⟫) t := fun t _ ↦ by
    refine (hs_exp_deriv t).congr_deriv ?_
    have hsub : a_hat t - a = Real.exp (-t) • e₁ := by
      dsimp [a_hat, a]; rw [add_smul, one_smul]; abel
    have hinner : ⟪Y (x t) t, a_hat t - a⟫ = Real.exp (-t) := by
      rw [hsub, inner_smul_right, show Y (x t) t = e₁ from rfl,
        real_inner_self_eq_norm_sq, he₁_norm]
      ring
    rw [hinner]; dsimp [s]; ring
  have hv_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt v_hat (v_hat' t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ 1 + (2 / 3 : ℝ) * Real.exp (-r))
        (-(2 / 3 : ℝ) * Real.exp (-t)) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_add ((hs_exp_deriv t).const_mul (2 / 3 : ℝ))).congr_deriv
        (by ring)
    exact ((hasDerivAt_const t e₀).fun_add (h1.smul_const e₁)).congr_deriv (by simp [v_hat'])
  have ha_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt a_hat (a_hat' t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ 1 + Real.exp (-r)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hs_exp_deriv t)
    exact ((hasDerivAt_const t e₀).fun_add (h1.smul_const e₁)).congr_deriv (by simp [a_hat'])
  have hgrad_c : ∀ c : ℝ, gradient anisoPsi (e₀ + c • e₁) = e₀ + (2 * c) • e₁ := fun c ↦ by
    rw [(hasGradientAt_anisoPsi (e₀ + c • e₁)).gradient]
    have h0 : (e₀ + c • e₁) 0 = 1 := by simp [e₀, e₁]
    have h1 : (e₀ + c • e₁) 1 = c := by simp [e₀, e₁]
    rw [h0, h1, one_smul]
  have hv_ode : ∀ t ≥ (0 : ℝ),
      HasDerivAt (fun r ↦ gradient anisoPsi (v_hat r)) (-((4 / 3 : ℝ) * s t) • Y (x t) t) t :=
    fun t _ ↦ by
      have heq : (fun r ↦ gradient anisoPsi (v_hat r)) =
          fun r ↦ e₀ + (2 * (1 + (2 / 3 : ℝ) * Real.exp (-r))) • e₁ :=
        funext fun r ↦ hgrad_c (1 + (2 / 3 : ℝ) * Real.exp (-r))
      rw [heq]
      have hsc : HasDerivAt (fun r : ℝ ↦ 2 * (1 + (2 / 3 : ℝ) * Real.exp (-r)))
          (-(4 / 3 : ℝ) * Real.exp (-t)) t :=
        (((hasDerivAt_const t (1 : ℝ)).fun_add
          ((hs_exp_deriv t).const_mul (2 / 3 : ℝ))).const_mul 2).congr_deriv (by ring)
      refine ((hasDerivAt_const t e₀).fun_add (hsc.smul_const e₁)).congr_deriv ?_
      simp [s, Y]
  have ha_ode : ∀ t ≥ (0 : ℝ), HasDerivAt (fun r ↦ gradient anisoPsi (a_hat r))
      (((1 : ℝ) * (1 + (2 : ℝ) * ‖Y (x t) t‖ ^ 2)) •
        (gradient anisoPsi (v_hat t) - gradient anisoPsi (a_hat t))) t := fun t _ ↦ by
    have heq : (fun r ↦ gradient anisoPsi (a_hat r)) =
        fun r ↦ e₀ + (2 * (1 + Real.exp (-r))) • e₁ :=
      funext fun r ↦ hgrad_c (1 + Real.exp (-r))
    rw [heq]
    have hsc : HasDerivAt (fun r : ℝ ↦ 2 * (1 + Real.exp (-r))) (-2 * Real.exp (-t)) t :=
      (((hasDerivAt_const t (1 : ℝ)).fun_add (hs_exp_deriv t)).const_mul 2).congr_deriv (by ring)
    refine ((hasDerivAt_const t e₀).fun_add (hsc.smul_const e₁)).congr_deriv ?_
    have hcoeff : (1 : ℝ) * (1 + (2 : ℝ) * ‖Y (x t) t‖ ^ 2) = 3 := by
      simp [Y, he₁_norm]; norm_num
    rw [zero_add, hcoeff, show v_hat t = e₀ + (1 + (2 / 3 : ℝ) * Real.exp (-t)) • e₁ from rfl,
      show a_hat t = e₀ + (1 + Real.exp (-t)) • e₁ from rfl, hgrad_c, hgrad_c]
    have hsub : (e₀ + (2 * (1 + (2 / 3 : ℝ) * Real.exp (-t))) • e₁) -
        (e₀ + (2 * (1 + Real.exp (-t))) • e₁) = (-(2 / 3 : ℝ) * Real.exp (-t)) • e₁ := by
      module
    rw [hsub, smul_smul]; congr 1; ring
  have hv'_cont : ContinuousOn v_hat' (Ici (0 : ℝ)) :=
    ((continuous_const.mul (Real.continuous_exp.comp continuous_neg)).smul
      continuous_const).continuousOn
  have hgrad_ne : gradient anisoPsi a ≠ a := by
    intro h
    have hc := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h
    have hga : gradient anisoPsi a = e₀ + (2 * (1 : ℝ)) • e₁ := by
      simpa [a] using hgrad_c 1
    rw [hga] at hc
    simp [a, e₀, e₁] at hc
  have hav_ne : a_hat 0 ≠ v_hat 0 := by
    intro h
    have hc := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h
    simp [a_hat, v_hat, e₀, e₁] at hc
    norm_num at hc
  have hconv := natural_momentum_mirror_convergence
    (ψ := anisoPsi) (x := x) (x_d := x_d) (s := s) (Y := Y)
    (a_hat := a_hat) (a_hat' := a_hat') (v_hat := v_hat) (v_hat' := v_hat') (a := a)
    (lam := 1) (l := 1) (L := 2) (η := 2) (γ := 4 / 3) (β := 1) (μ := 2) (B_d := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (isSlidingSystem_fin1_zero_xd s) (fun _ _ ↦ by simp [x_d]) hY_loc
    strongConvexOn_anisoPsi (fun w ↦ (hasGradientAt_anisoPsi w).differentiableAt)
    norm_gradient_anisoPsi_sub_le hs_ode hv_deriv hv_ode ha_deriv ha_ode
    continuousOn_const hv'_cont
  exact ⟨anisoPsi, x, x_d, s, Y, a_hat, a_hat', v_hat, v_hat', a, 1, 1, 2, 2, 4 / 3, 1, 2, 0,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    isSlidingSystem_fin1_zero_xd s, fun _ _ ↦ by simp [x_d], hY_loc,
    strongConvexOn_anisoPsi, fun w ↦ (hasGradientAt_anisoPsi w).differentiableAt,
    norm_gradient_anisoPsi_sub_le, hgrad_ne, hav_ne, hs_ode, hv_deriv, hv_ode, ha_deriv, ha_ode,
    continuousOn_const, hv'_cont, hconv.2.2.2.2.2.2.2.1, hconv.2.2.2.2.2.2.2.2⟩

end NaturalMomentum

end Papers.arxiv_1912_13154
