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

public import Papers.arxiv_1912_13154.BregmanAdaptation
public import Papers.arxiv_1912_13154.SlidingBootstrap

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_1912_13154.SlidingFilter

/-!
# Composite Adaptation, Alphatron–Tyukin Equivalence, and Nonlinear Momentum Laws

This module formalizes Sections 6.2–6.3 (Propositions 6.3–6.5, with proofs in Appendices
F.10–F.12) and Appendix D (Lemma D.1, with proof in Appendix G.2) of Boffi and Slotine, *Implicit
Regularization and Momentum Algorithms in Nonlinearly Parameterized Adaptive Control and
Prediction* (`arXiv:1912.13154v7`):

1. **First-order non-filtered composite adaptation law (Section 6.2, Proposition 6.3)**:
   for an `(m + 1)`-st order sliding system `(x, x_d, s)` with
   `s' = -η s + ⟪Y(x, t), a_hat - a⟫` and
   `a_hat' = -(γ s + κ ⟪Y(x, t), a_hat - a⟫) • P Y(x, t)` (`γ, κ > 0`, `P = Pᵀ > 0`), the
   Lyapunov function `V = (1/2) s^2 + (1/(2 γ)) (a_hat - a)ᵀ P⁻¹ (a_hat - a)` satisfies
   `V' = -η s^2 - (κ / γ) f̃^2`. Coupled with `linearSliding_bootstrap`, `(s, a_hat, x)` remain
   bounded, `f̃ ∈ L^∞ ∩ L²`, `s ∈ L^∞ ∩ L²`, `s(t) → 0`, and `x(t) - x_d(t) → 0`.
2. **Higher-order (momentum) composite adaptation law (Section 6.2, Proposition 6.4)**:
   for `v_hat' = -(γ s + κ ⟪Y(x, t), a_hat - a⟫) • Y(x, t)` and
   `a_hat' = β N (v_hat - a_hat)` with `N = 1 + μ ‖Y(x, t)‖^2` and
   `μ > (γ / β) * (1 / η + κ / γ)`, the Lyapunov function
   `V = (1/2) s^2 + (1/(2 γ)) (‖v_hat - a‖^2 + ‖a_hat - v_hat‖^2)` combined with
   `linearSliding_bootstrap` yields bounded `(s, v_hat, a_hat, x)`, `v_hat - a_hat ∈ L²`,
   `s ∈ L^∞ ∩ L²`, `f̃ ∈ L^∞ ∩ L²`, `s(t) → 0`, and `x(t) - x_d(t) → 0`.
3. **Alphatron–Tyukin kernel and Euler equivalence (Appendix D, Lemma D.1)**:
   closed-loop discrete-time Alphatron weight recursion `alphatronWeight`, RKHS feature iterate
   `alphatronFeatureVec`, discrete kernel predictor `alphatron_kernel_representation`,
   continuous-time Tyukin integral kernel representation `tyukin_integral_kernel_representation`
   with general gain matrix `P : Matrix (Fin p) (Fin p) ℝ`, and exact step-by-step forward-Euler
   coincidence `tyukin_euler_eq_alphatron` on online (`m = 1`) data.
4. **Momentum adaptation law for nonlinearly parameterized systems (Section 6.3, Proposition 6.5)**:
   under Tyukin monotonicity (Assumption 2.2) and uniform-in-time local boundedness
   (Assumption 2.1), for `v_hat' = -γ f̃ α(x, t)` and `a_hat' = β N (v_hat - a_hat)` with
   `N = 1 + μ ‖α(x, t)‖^2` and `μ > γ D₁ / β`, the Lyapunov function
   `V = (1/(2 γ)) (‖v_hat - a‖^2 + ‖a_hat - v_hat‖^2)` combined with
   `errorModel_convergence_of_integrableOn` (Lemma C.2) yields bounded `(s, v_hat, a_hat, x)`,
   `f̃ ∈ L^∞ ∩ L²`, `a_hat - v_hat ∈ L²`, `s ∈ L^∞ ∩ L²`, `s(t) → 0`, and `x(t) - x_d(t) → 0`.

All declarations live in `namespace Papers.arxiv_1912_13154`.

## Main declarations

- `composite_firstOrder_convergence`: first-order non-filtered composite adaptation convergence
  (Proposition 6.3).
- `composite_higherOrder_convergence`: higher-order momentum composite adaptation convergence
  (Proposition 6.4).
- `alphatronWeight`, `alphatronWeight_def`, `alphatronWeight_eq_sum`, `alphatronFeatureVec`,
  `alphatronFeatureVec_def`, `alphatronFeatureVec_eq_sum`, `alphatronFeatureVec_succ`,
  `alphatron_kernel_representation`, `tyukin_integral_kernel_representation`,
  `tyukin_euler_eq_alphatron`: Alphatron–Tyukin kernel and discretization equivalence (Lemma D.1).
- `momentum_tyukin_convergence`: nonlinearly parameterized momentum adaptation convergence
  (Proposition 6.5).

## Source correspondence

All references are to `arXiv:1912.13154v7`:
- Section 6.2 & Appendix F.10 (Proposition 6.3): `composite_firstOrder_convergence`.
- Section 6.2 & Appendix F.11 (Proposition 6.4): `composite_higherOrder_convergence`.
- Appendix D & Appendix G.2 (Lemma D.1): `alphatronWeight`, `alphatronWeight_def`,
  `alphatronWeight_eq_sum`, `alphatronFeatureVec`, `alphatronFeatureVec_def`,
  `alphatronFeatureVec_eq_sum`, `alphatronFeatureVec_succ`, `alphatron_kernel_representation`,
  `tyukin_integral_kernel_representation`, `tyukin_euler_eq_alphatron`.
- Section 6.3 & Appendix F.12 (Proposition 6.5): `momentum_tyukin_convergence`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_1912_13154

section Helpers

private lemma hasDerivAt_inv_two_mul_norm_sq_diff {p : ℕ}
    {u v : ℝ → EuclideanSpace ℝ (Fin p)}
    {u' v' : EuclideanSpace ℝ (Fin p)} {γ t : ℝ} (hγ : 0 < γ)
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun τ ↦ (1 / (2 * γ)) * ‖u τ - v τ‖ ^ 2)
      ((1 / γ) * ⟪u t - v t, u' - v'⟫) t := by
  have hd := hasDerivAt_norm_sq (w := fun τ ↦ u τ - v τ) (hu.fun_sub hv)
  refine (hd.const_mul (1 / (2 * γ))).congr_deriv ?_
  field_simp [hγ.ne']

private lemma composite_higherOrder_lyapunov_step {p : ℕ}
    (uv y : EuclideanSpace ℝ (Fin p)) {s_t ft η γ κ β μ θ ε : ℝ}
    (hη : 0 < η) (hγ : 0 < γ) (hκ : 0 < κ) (hβ : 0 < β) (hμ : 0 < μ)
    (hθ_eq : θ = ((γ / β) * (1 / η + κ / γ)) / μ)
    (hε_eq : ε = 1 - θ) :
    -η * s_t ^ 2 - (κ / γ) * ft ^ 2 -
        (β / γ) * (1 + μ * ‖y‖ ^ 2) * ‖uv‖ ^ 2 +
        2 * (s_t + (κ / γ) * ft) * ⟪uv, y⟫ ≤
      -(ε * η * s_t ^ 2 + ε * (κ / γ) * ft ^ 2 + (β / γ) * ‖uv‖ ^ 2) := by
  have hsum_pos : 0 < 1 / η + κ / γ := by positivity
  have hθ_pos : 0 < θ := by rw [hθ_eq]; positivity
  set w := ‖uv‖ * ‖y‖
  have hCS : |⟪uv, y⟫| ≤ w := abs_real_inner_le_norm _ _
  have hterm1 : 2 * s_t * ⟪uv, y⟫ ≤ θ * η * s_t ^ 2 + (1 / (θ * η)) * w ^ 2 := by
    have h1 : 2 * s_t * ⟪uv, y⟫ ≤ 2 * |s_t| * w := by
      have ha : s_t * ⟪uv, y⟫ ≤ |s_t| * |⟪uv, y⟫| := by rw [← abs_mul]; exact le_abs_self _
      nlinarith [abs_nonneg s_t]
    have h2w : (θ * η) * (2 * |s_t| * w) ≤ (θ * η) ^ 2 * s_t ^ 2 + w ^ 2 := by
      have hexp : (θ * η * |s_t| - w) ^ 2 =
          (θ * η) ^ 2 * s_t ^ 2 - 2 * (θ * η) * |s_t| * w + w ^ 2 := by
        rw [sub_sq, mul_pow, sq_abs]; ring
      linarith [sq_nonneg (θ * η * |s_t| - w)]
    have hmul : θ * η * (2 * |s_t| * w) ≤ θ * η * (θ * η * s_t ^ 2 + (1 / (θ * η)) * w ^ 2) := by
      have hr : θ * η * (θ * η * s_t ^ 2 + (1 / (θ * η)) * w ^ 2) =
          (θ * η) ^ 2 * s_t ^ 2 + w ^ 2 := by
        field_simp [(mul_pos hθ_pos hη).ne']
      rw [hr]; exact h2w
    exact h1.trans (le_of_mul_le_mul_left hmul (mul_pos hθ_pos hη))
  have hterm2 : 2 * (κ / γ) * ft * ⟪uv, y⟫ ≤
      θ * (κ / γ) * ft ^ 2 + (κ / (θ * γ)) * w ^ 2 := by
    have hpos : 0 < κ / γ := div_pos hκ hγ
    have h1 : 2 * (κ / γ) * ft * ⟪uv, y⟫ ≤ 2 * (κ / γ) * |ft| * w := by
      have ha : ft * ⟪uv, y⟫ ≤ |ft| * w :=
        (by rw [← abs_mul]; exact le_abs_self _ : ft * ⟪uv, y⟫ ≤ |ft| * |⟪uv, y⟫|).trans
          (mul_le_mul_of_nonneg_left hCS (abs_nonneg _))
      nlinarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ 2 * (κ / γ) by positivity)]
    have h2w : 2 * θ * |ft| * w ≤ θ ^ 2 * ft ^ 2 + w ^ 2 := by
      have hexp : (θ * |ft| - w) ^ 2 = θ ^ 2 * ft ^ 2 - 2 * θ * |ft| * w + w ^ 2 := by
        rw [sub_sq, mul_pow, sq_abs]; ring
      linarith [sq_nonneg (θ * |ft| - w)]
    have hm2 := mul_le_mul_of_nonneg_left h2w hpos.le
    have hmul : θ * (2 * (κ / γ) * |ft| * w) ≤
        θ * (θ * (κ / γ) * ft ^ 2 + (κ / (θ * γ)) * w ^ 2) := by
      have hr : θ * (θ * (κ / γ) * ft ^ 2 + (κ / (θ * γ)) * w ^ 2) =
          (κ / γ) * (θ ^ 2 * ft ^ 2 + w ^ 2) := by field_simp [hθ_pos.ne', hγ.ne']
      have hl : θ * (2 * (κ / γ) * |ft| * w) = (κ / γ) * (2 * θ * |ft| * w) := by ring
      rw [hl, hr]; exact hm2
    exact h1.trans (le_of_mul_le_mul_left hmul hθ_pos)
  have hcoeff : 1 / (θ * η) + κ / (θ * γ) = β * μ / γ := by
    rw [hθ_eq]; field_simp [hη.ne', hγ.ne', hβ.ne', hμ.ne', hsum_pos.ne']
  have h2 : (1 / (θ * η)) * w ^ 2 + (κ / (θ * γ)) * w ^ 2 =
      (β * μ / γ) * ‖y‖ ^ 2 * ‖uv‖ ^ 2 := by
    rw [← add_mul, hcoeff]; dsimp [w]; ring
  have hdist1 : 2 * (s_t + (κ / γ) * ft) * ⟪uv, y⟫ =
      2 * s_t * ⟪uv, y⟫ + 2 * (κ / γ) * ft * ⟪uv, y⟫ := by ring
  have hdist2 : (β / γ) * (1 + μ * ‖y‖ ^ 2) * ‖uv‖ ^ 2 =
      (β / γ) * ‖uv‖ ^ 2 + (β * μ / γ) * ‖y‖ ^ 2 * ‖uv‖ ^ 2 := by ring
  have hdist3 : (1 - θ) * η * s_t ^ 2 + (1 - θ) * (κ / γ) * ft ^ 2 =
      η * s_t ^ 2 - θ * η * s_t ^ 2 + (κ / γ) * ft ^ 2 - θ * (κ / γ) * ft ^ 2 := by ring
  rw [hε_eq]
  linarith [hterm1, hterm2, h2, hdist1, hdist2, hdist3]

private lemma nonlinear_momentum_lyapunov_step {p : ℕ}
    (ea uv α_t : EuclideanSpace ℝ (Fin p)) {ft D₁ γ β μ ε : ℝ}
    (hD₁ : 0 < D₁) (hγ : 0 < γ) (hβ : 0 < β) (hμ : 0 < μ)
    (h1mε_eq : 1 - ε = γ * D₁ / (β * μ))
    (htyuk : (1 / D₁) * ft ^ 2 ≤ ⟪ea, α_t⟫ * ft) :
    -⟪ea, α_t⟫ * ft - (β / γ) * (1 + μ * ‖α_t‖ ^ 2) * ‖uv‖ ^ 2 +
        2 * ft * ⟪uv, α_t⟫ ≤
      -((ε / D₁) * ft ^ 2 + (β / γ) * ‖uv‖ ^ 2) := by
  set w := ‖uv‖ * ‖α_t‖
  have hCS : 2 * ft * ⟪uv, α_t⟫ ≤ 2 * |ft| * w := by
    have h1 : ft * ⟪uv, α_t⟫ ≤ |ft| * |⟪uv, α_t⟫| := by rw [← abs_mul]; exact le_abs_self _
    have h2 : |⟪uv, α_t⟫| ≤ w := abs_real_inner_le_norm _ _
    nlinarith [abs_nonneg ft]
  have h1mε_pos : 0 < 1 - ε := by rw [h1mε_eq]; positivity
  have hcross : 2 * |ft| * w ≤ ((1 - ε) / D₁) * ft ^ 2 + (β * μ / γ) * w ^ 2 := by
    have h2w : ((1 - ε) / D₁) * (2 * |ft| * w) ≤ ((1 - ε) / D₁) ^ 2 * ft ^ 2 + w ^ 2 := by
      have hexp : (((1 - ε) / D₁) * |ft| - w) ^ 2 =
          ((1 - ε) / D₁) ^ 2 * ft ^ 2 - 2 * ((1 - ε) / D₁) * |ft| * w + w ^ 2 := by
        rw [sub_sq, mul_pow, sq_abs]; ring
      linarith [sq_nonneg (((1 - ε) / D₁) * |ft| - w)]
    have hprod : ((1 - ε) / D₁) * (β * μ / γ) = 1 := by
      rw [h1mε_eq]; field_simp [hD₁.ne', hβ.ne', hμ.ne', hγ.ne']
    have hmul : ((1 - ε) / D₁) * (2 * |ft| * w) ≤
        ((1 - ε) / D₁) * (((1 - ε) / D₁) * ft ^ 2 + (β * μ / γ) * w ^ 2) := by
      have hr : ((1 - ε) / D₁) * (((1 - ε) / D₁) * ft ^ 2 + (β * μ / γ) * w ^ 2) =
          ((1 - ε) / D₁) ^ 2 * ft ^ 2 + w ^ 2 := by
        calc ((1 - ε) / D₁) * (((1 - ε) / D₁) * ft ^ 2 + (β * μ / γ) * w ^ 2)
            = ((1 - ε) / D₁) ^ 2 * ft ^ 2 + (((1 - ε) / D₁) * (β * μ / γ)) * w ^ 2 := by ring
          _ = ((1 - ε) / D₁) ^ 2 * ft ^ 2 + w ^ 2 := by rw [hprod, one_mul]
      rw [hr]; exact h2w
    exact le_of_mul_le_mul_left hmul (div_pos h1mε_pos hD₁)
  have hsplit_N : (β / γ) * (1 + μ * ‖α_t‖ ^ 2) * ‖uv‖ ^ 2 =
      (β / γ) * ‖uv‖ ^ 2 + (β * μ / γ) * w ^ 2 := by dsimp [w]; ring
  have hsplit_eps : (1 / D₁) * ft ^ 2 = (ε / D₁) * ft ^ 2 + ((1 - ε) / D₁) * ft ^ 2 := by ring
  linarith

end Helpers

/-! ### 1. First-Order and Higher-Order Composite Adaptation -/

section CompositeAdaptation

variable {m p : ℕ}

/-- **First-order non-filtered composite adaptation law** (Proposition 6.3,
label: `prop:comp_adapt`):
for an `(m + 1)`-st order sliding system `(x, x_d, s)` with bounded desired trajectory `x_d`,
locally bounded regressor `Y`, sliding dynamics `s' = -η s + ⟪Y(x, t), a_hat - a⟫`, and composite
adaptation law `a_hat' = -(γ s + κ ⟪Y(x, t), a_hat - a⟫) • P Y(x, t)` (`η, γ, κ > 0`, `P` symmetric
positive-definite), the Lyapunov function
`V = (1/2) s^2 + (1/(2 γ)) (a_hat - a)ᵀ P⁻¹ (a_hat - a)` satisfies `V' = -η s^2 - (κ / γ) f̃^2`.
Hence `(s, a_hat, x)` remain bounded, `⟪Y(x, t), a_hat - a⟫ ∈ L^∞ ∩ L²`, `s ∈ L^∞ ∩ L²`,
`s(t) → 0`, and `x(t) - x_d(t) → 0`. -/
theorem composite_firstOrder_convergence
    {lam η γ κ B_d : ℝ}
    {x x_d : ℝ → EuclideanSpace ℝ (Fin (m + 1))}
    {s : ℝ → ℝ}
    {Y : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → EuclideanSpace ℝ (Fin p)}
    {a_hat : ℝ → EuclideanSpace ℝ (Fin p)}
    {P : Matrix (Fin p) (Fin p) ℝ}
    {a : EuclideanSpace ℝ (Fin p)}
    (hη : 0 < η) (hγ : 0 < γ) (hκ : 0 < κ)
    (hP : P.PosDef)
    (hsys : IsSlidingSystem lam x x_d s)
    (hx_d : ∀ t ≥ (0 : ℝ), ‖x_d t‖ ≤ B_d)
    (hY_loc : IsRegressorLocallyBounded Y)
    (hs_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt s (-η * s t + ⟪Y (x t) t, a_hat t - a⟫) t)
    (ha_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt a_hat
      (-((γ * s t + κ * ⟪Y (x t) t, a_hat t - a⟫) • Matrix.toEuclideanLin P (Y (x t) t))) t)
    (hY_cont : ContinuousOn (fun t ↦ Y (x t) t) (Ici (0 : ℝ))) :
    (∃ B ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |s t| ≤ B ∧ ‖a_hat t - a‖ ≤ B) ∧
    (∃ B_x ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ B_x) ∧
    (∃ B_f ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |⟪Y (x t) t, a_hat t - a⟫| ≤ B_f) ∧
    IntegrableOn (fun t ↦ s t ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ ⟪Y (x t) t, a_hat t - a⟫ ^ 2) (Ici (0 : ℝ)) volume ∧
    Tendsto s atTop (𝓝 0) ∧
    Tendsto (fun t ↦ x t - x_d t) atTop (𝓝 0) := by
  have hPinv_pd : P⁻¹.PosDef := hP.inv
  have hPinv_P : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP.det_pos.ne')
  have hPinv_sym : (P⁻¹)ᵀ = P⁻¹ := by simpa [Matrix.IsHermitian] using hPinv_pd.isHermitian
  obtain ⟨cP, hcP_pos, hcP⟩ := exists_pos_mul_norm_sq_le_quadForm hPinv_pd
  set f_tilde : ℝ → ℝ := fun t ↦ ⟪Y (x t) t, a_hat t - a⟫
  set V : ℝ → ℝ := fun τ ↦
    (1 / 2 : ℝ) * s τ ^ 2 + (1 / γ) * ((1 / 2 : ℝ) * quadForm P⁻¹ (a_hat τ - a))
  set g : ℝ → ℝ := fun t ↦ η * s t ^ 2 + (κ / γ) * f_tilde t ^ 2
  have hV_nn : ∀ t ≥ (0 : ℝ), 0 ≤ V t := fun t _ ↦
    add_nonneg (by positivity)
      (mul_nonneg (by positivity)
        (mul_nonneg (by norm_num) (quadForm_nonneg hPinv_pd.posSemidef _)))
  have hV_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt V (-g t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * s τ ^ 2) (s t * (-η * s t + f_tilde t)) t := by
      refine (((hs_deriv t ht).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv ?_; ring
    have h2 := (hasDerivAt_half_quadForm hPinv_sym ((ha_deriv t ht).sub_const a)).const_mul (1 / γ)
    refine (h1.fun_add h2).congr_deriv ?_
    set c := γ * s t + κ * f_tilde t
    have hmul : (EuclideanSpace.equiv (Fin p) ℝ).symm
        (P⁻¹.mulVec (-(c • Matrix.toEuclideanLin P (Y (x t) t))).ofLp) = (-c) • Y (x t) t := by
      ext i
      change (P⁻¹ *ᵥ (-(c • (P *ᵥ (Y (x t) t).ofLp)))) i = (-c) * (Y (x t) t).ofLp i
      rw [Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hPinv_P, Matrix.one_mulVec]
      simp [Pi.neg_apply, Pi.smul_apply]
    rw [hmul, inner_smul_right, real_inner_comm (Y (x t) t) (a_hat t - a)]
    dsimp [g, c, f_tilde]
    field_simp [hγ.ne']
    ring
  have hs_cont : ContinuousOn s (Ici (0 : ℝ)) := fun t ht ↦
    (hs_deriv t ht).continuousAt.continuousWithinAt
  have ha_cont : ContinuousOn a_hat (Ici (0 : ℝ)) := fun t ht ↦
    (ha_deriv t ht).continuousAt.continuousWithinAt
  have hf_cont : ContinuousOn f_tilde (Ici (0 : ℝ)) :=
    hY_cont.inner (ha_cont.sub continuousOn_const)
  have hg_cont : ContinuousOn g (Ici (0 : ℝ)) :=
    (continuousOn_const.mul (hs_cont.pow 2)).add (continuousOn_const.mul (hf_cont.pow 2))
  obtain ⟨hV_le, hg_int, _⟩ := lyapunov_nonneg_antitone_and_integrableOn hV_nn hV_deriv
    hg_cont.neg hg_cont (fun t _ ↦ by dsimp [g]; positivity) (fun _ _ ↦ le_rfl)
  have hs_L2 : IntegrableOn (fun t ↦ s t ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul hη (hs_cont.pow 2) (fun _ _ ↦ sq_nonneg _)
      (fun t _ ↦ by dsimp [g]; linarith [show 0 ≤ (κ / γ) * f_tilde t ^ 2 by positivity]) hg_int
  have hf_L2 : IntegrableOn (fun t ↦ f_tilde t ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul (div_pos hκ hγ) (hf_cont.pow 2) (fun _ _ ↦ sq_nonneg _)
      (fun t _ ↦ by dsimp [g]; linarith [show 0 ≤ η * s t ^ 2 by positivity]) hg_int
  set B : ℝ := max (Real.sqrt (2 * V 0)) (Real.sqrt (2 * γ * V 0 / cP))
  have hB_nn : 0 ≤ B := le_max_of_le_left (Real.sqrt_nonneg _)
  have hbd : ∀ t ≥ (0 : ℝ), |s t| ≤ B ∧ ‖a_hat t - a‖ ≤ B := fun t ht ↦ by
    have hVt := hV_le t ht
    have hs2 : s t ^ 2 ≤ 2 * V 0 := by
      dsimp only [V] at hVt ⊢
      have : 0 ≤ (1 / γ) * ((1 / 2 : ℝ) * quadForm P⁻¹ (a_hat t - a)) :=
        mul_nonneg (by positivity)
          (mul_nonneg (by norm_num) (quadForm_nonneg hPinv_pd.posSemidef _))
      linarith
    have ha2 : ‖a_hat t - a‖ ^ 2 ≤ 2 * γ * V 0 / cP := by
      have hq := hcP (a_hat t - a)
      have h1 : (1 / (2 * γ)) * (cP * ‖a_hat t - a‖ ^ 2) ≤ V 0 := by
        have hmul : (1 / γ) * ((1 / 2 : ℝ) * (cP * ‖a_hat t - a‖ ^ 2)) ≤
            (1 / γ) * ((1 / 2 : ℝ) * quadForm P⁻¹ (a_hat t - a)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (by norm_num)) (by positivity)
        have : 0 ≤ (1 / 2 : ℝ) * s t ^ 2 := by positivity
        have hrew : (1 / γ) * ((1 / 2 : ℝ) * (cP * ‖a_hat t - a‖ ^ 2)) =
            (1 / (2 * γ)) * (cP * ‖a_hat t - a‖ ^ 2) := by ring
        dsimp only [V] at hVt ⊢; linarith
      rw [le_div_iff₀ hcP_pos]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * γ)
      have h3 : (2 * γ) * ((1 / (2 * γ)) * (cP * ‖a_hat t - a‖ ^ 2)) = cP * ‖a_hat t - a‖ ^ 2 := by
        field_simp [hγ.ne']
      linarith
    refine ⟨?_, ?_⟩
    · rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt hs2).trans (le_max_left _ _)
    · rw [← Real.sqrt_sq (norm_nonneg _)]; exact (Real.sqrt_le_sqrt ha2).trans (le_max_right _ _)
  have hB_d : 0 ≤ B_d := (norm_nonneg (x_d 0)).trans (hx_d 0 le_rfl)
  obtain ⟨hx_bd, _, hf_bd, hs_lim, hx_lim⟩ :=
    linearSliding_bootstrap hη hsys hB_d hx_d hY_loc hB_nn (fun t ht ↦ (hbd t ht).1)
      hB_nn (fun t ht ↦ (hbd t ht).2) hs_deriv hs_L2
  exact ⟨⟨B, hB_nn, hbd⟩, hx_bd, hf_bd, hs_L2, hf_L2, hs_lim, hx_lim⟩

/-- **Higher-order composite adaptation law** (Proposition 6.4, label: `prop:ho_comp`):
for an `(m + 1)`-st order sliding system `(x, x_d, s)` with bounded desired trajectory `x_d`,
locally bounded regressor `Y`, sliding dynamics `s' = -η s + ⟪Y(x, t), a_hat - a⟫`, and momentum
composite law `v_hat' = -(γ s + κ ⟪Y(x, t), a_hat - a⟫) • Y(x, t)`,
`a_hat' = β (1 + μ ‖Y(x, t)‖^2) • (v_hat - a_hat)` with `η, γ, κ, β > 0` and
`μ > (γ / β) * (1 / η + κ / γ)`, all trajectories `(s, v_hat, a_hat, x)` remain bounded,
`v_hat - a_hat ∈ L²`, `s ∈ L^∞ ∩ L²`, `⟪Y(x, t), a_hat - a⟫ ∈ L^∞ ∩ L²`, `s(t) → 0`, and
`x(t) - x_d(t) → 0`. -/
theorem composite_higherOrder_convergence
    {lam η γ κ β μ B_d : ℝ}
    {x x_d : ℝ → EuclideanSpace ℝ (Fin (m + 1))}
    {s : ℝ → ℝ}
    {Y : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → EuclideanSpace ℝ (Fin p)}
    {a_hat v_hat : ℝ → EuclideanSpace ℝ (Fin p)}
    {a : EuclideanSpace ℝ (Fin p)}
    (hη : 0 < η) (hγ : 0 < γ) (hκ : 0 < κ) (hβ : 0 < β)
    (hμ : (γ / β) * (1 / η + κ / γ) < μ)
    (hsys : IsSlidingSystem lam x x_d s)
    (hx_d : ∀ t ≥ (0 : ℝ), ‖x_d t‖ ≤ B_d)
    (hY_loc : IsRegressorLocallyBounded Y)
    (hs_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt s (-η * s t + ⟪Y (x t) t, a_hat t - a⟫) t)
    (hv_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt v_hat (-((γ * s t + κ * ⟪Y (x t) t, a_hat t - a⟫) • Y (x t) t)) t)
    (ha_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt a_hat ((β * (1 + μ * ‖Y (x t) t‖ ^ 2)) • (v_hat t - a_hat t)) t)
    (hY_cont : ContinuousOn (fun t ↦ Y (x t) t) (Ici (0 : ℝ))) :
    (∃ B ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ),
      |s t| ≤ B ∧ ‖v_hat t - a‖ ≤ B ∧ ‖a_hat t - a‖ ≤ B ∧ ‖v_hat t - a_hat t‖ ≤ B) ∧
    (∃ B_x ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ B_x) ∧
    (∃ B_f ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |⟪Y (x t) t, a_hat t - a⟫| ≤ B_f) ∧
    IntegrableOn (fun t ↦ ‖v_hat t - a_hat t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ s t ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ ⟪Y (x t) t, a_hat t - a⟫ ^ 2) (Ici (0 : ℝ)) volume ∧
    Tendsto s atTop (𝓝 0) ∧
    Tendsto (fun t ↦ x t - x_d t) atTop (𝓝 0) := by
  have hsum_pos : 0 < 1 / η + κ / γ := by positivity
  have hμ_pos : 0 < μ := (mul_pos (div_pos hγ hβ) hsum_pos).trans hμ
  set θ : ℝ := ((γ / β) * (1 / η + κ / γ)) / μ
  have hε_pos : 0 < 1 - θ := sub_pos.mpr ((div_lt_one hμ_pos).mpr hμ)
  set ε : ℝ := 1 - θ
  set f_tilde : ℝ → ℝ := fun t ↦ ⟪Y (x t) t, a_hat t - a⟫
  set V : ℝ → ℝ := fun τ ↦
    (1 / 2 : ℝ) * s τ ^ 2 + (1 / (2 * γ)) * ‖v_hat τ - a‖ ^ 2 +
      (1 / (2 * γ)) * ‖a_hat τ - v_hat τ‖ ^ 2
  set V' : ℝ → ℝ := fun t ↦
    -η * s t ^ 2 - (κ / γ) * f_tilde t ^ 2 -
      (β / γ) * (1 + μ * ‖Y (x t) t‖ ^ 2) * ‖a_hat t - v_hat t‖ ^ 2 +
      2 * (s t + (κ / γ) * f_tilde t) * ⟪a_hat t - v_hat t, Y (x t) t⟫
  set g : ℝ → ℝ := fun t ↦
    ε * η * s t ^ 2 + ε * (κ / γ) * f_tilde t ^ 2 + (β / γ) * ‖a_hat t - v_hat t‖ ^ 2
  have hV_nn : ∀ t ≥ (0 : ℝ), 0 ≤ V t := fun t _ ↦ by dsimp [V]; positivity
  have hV_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt V (V' t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * s τ ^ 2) (s t * (-η * s t + f_tilde t)) t := by
      refine (((hs_deriv t ht).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv ?_; ring
    have h2 : HasDerivAt (fun τ ↦ (1 / (2 * γ)) * ‖v_hat τ - a‖ ^ 2)
        ((1 / γ) * ⟪v_hat t - a, -((γ * s t + κ * f_tilde t) • Y (x t) t)⟫) t := by
      simpa using hasDerivAt_inv_two_mul_norm_sq_diff hγ (hv_deriv t ht) (hasDerivAt_const t a)
    have h3 : HasDerivAt (fun τ ↦ (1 / (2 * γ)) * ‖a_hat τ - v_hat τ‖ ^ 2)
        ((1 / γ) * ⟪a_hat t - v_hat t,
          (β * (1 + μ * ‖Y (x t) t‖ ^ 2)) • (v_hat t - a_hat t) -
            -((γ * s t + κ * f_tilde t) • Y (x t) t)⟫) t :=
      hasDerivAt_inv_two_mul_norm_sq_diff hγ (ha_deriv t ht) (hv_deriv t ht)
    refine ((h1.fun_add h2).fun_add h3).congr_deriv ?_
    have hsplit : a_hat t - a = (a_hat t - v_hat t) + (v_hat t - a) := by abel
    have hneg_va : v_hat t - a_hat t = -(a_hat t - v_hat t) := by abel
    rw [inner_neg_right, inner_smul_right, inner_sub_right, inner_smul_right, hneg_va,
      inner_neg_right, real_inner_self_eq_norm_sq, inner_neg_right, inner_smul_right]
    have hf_split : f_tilde t = ⟪a_hat t - v_hat t, Y (x t) t⟫ + ⟪v_hat t - a, Y (x t) t⟫ := by
      dsimp [f_tilde]
      rw [hsplit, inner_add_right, real_inner_comm (Y (x t) t) (a_hat t - v_hat t),
        real_inner_comm (Y (x t) t) (v_hat t - a)]
    have hvY : ⟪v_hat t - a, Y (x t) t⟫ = f_tilde t - ⟪a_hat t - v_hat t, Y (x t) t⟫ := by linarith
    rw [hvY]; dsimp [V']; field_simp [hγ.ne']; ring
  have hs_cont : ContinuousOn s (Ici (0 : ℝ)) := fun t ht ↦
    (hs_deriv t ht).continuousAt.continuousWithinAt
  have ha_cont : ContinuousOn a_hat (Ici (0 : ℝ)) := fun t ht ↦
    (ha_deriv t ht).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v_hat (Ici (0 : ℝ)) := fun t ht ↦
    (hv_deriv t ht).continuousAt.continuousWithinAt
  have hf_cont : ContinuousOn f_tilde (Ici (0 : ℝ)) :=
    hY_cont.inner (ha_cont.sub continuousOn_const)
  have hV'_cont : ContinuousOn V' (Ici (0 : ℝ)) :=
    (((continuousOn_const.mul (hs_cont.pow 2)).sub (continuousOn_const.mul (hf_cont.pow 2))).sub
      ((continuousOn_const.mul (continuousOn_const.add
        (continuousOn_const.mul (hY_cont.norm.pow 2)))).mul
        ((ha_cont.sub hv_cont).norm.pow 2))).add
      ((continuousOn_const.mul (hs_cont.add (continuousOn_const.mul hf_cont))).mul
        ((ha_cont.sub hv_cont).inner hY_cont))
  have hg_cont : ContinuousOn g (Ici (0 : ℝ)) :=
    ((continuousOn_const.mul (hs_cont.pow 2)).add (continuousOn_const.mul (hf_cont.pow 2))).add
      (continuousOn_const.mul ((ha_cont.sub hv_cont).norm.pow 2))
  obtain ⟨hV_le, hg_int, _⟩ := lyapunov_nonneg_antitone_and_integrableOn hV_nn hV_deriv
    hV'_cont hg_cont (fun t _ ↦ by dsimp [g]; positivity) fun t _ ↦
      composite_higherOrder_lyapunov_step (a_hat t - v_hat t) (Y (x t) t)
        hη hγ hκ hβ hμ_pos rfl rfl
  have hs_L2 : IntegrableOn (fun t ↦ s t ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul (mul_pos hε_pos hη) (hs_cont.pow 2) (fun _ _ ↦ sq_nonneg _)
      (fun t _ ↦ by
        dsimp [g]; linarith [show 0 ≤ ε * (κ / γ) * f_tilde t ^ 2 +
          (β / γ) * ‖a_hat t - v_hat t‖ ^ 2 by positivity]) hg_int
  have hf_L2 : IntegrableOn (fun t ↦ f_tilde t ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul (mul_pos hε_pos (div_pos hκ hγ)) (hf_cont.pow 2)
      (fun _ _ ↦ sq_nonneg _) (fun t _ ↦ by
        dsimp [g]; linarith [show 0 ≤ ε * η * s t ^ 2 +
          (β / γ) * ‖a_hat t - v_hat t‖ ^ 2 by positivity]) hg_int
  have hdiff_L2 : IntegrableOn (fun t ↦ ‖v_hat t - a_hat t‖ ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul (f := fun t ↦ ‖v_hat t - a_hat t‖ ^ 2) (div_pos hβ hγ)
      ((hv_cont.sub ha_cont).norm.pow 2) (fun _ _ ↦ sq_nonneg _)
      (fun t _ ↦ by
        rw [norm_sub_rev (v_hat t) (a_hat t)]
        dsimp [g]; linarith [show 0 ≤ ε * η * s t ^ 2 +
          ε * (κ / γ) * f_tilde t ^ 2 by positivity]) hg_int
  set B₀ : ℝ := max (Real.sqrt (2 * V 0)) (Real.sqrt (2 * γ * V 0))
  set B : ℝ := 2 * B₀
  have hB₀_nn : 0 ≤ B₀ := le_max_of_le_left (Real.sqrt_nonneg _)
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hbd : ∀ t ≥ (0 : ℝ),
      |s t| ≤ B ∧ ‖v_hat t - a‖ ≤ B ∧ ‖a_hat t - a‖ ≤ B ∧ ‖v_hat t - a_hat t‖ ≤ B :=
    fun t ht ↦ by
      have hVt := hV_le t ht
      have hs2 : s t ^ 2 ≤ 2 * V 0 := by
        dsimp only [V] at hVt ⊢
        linarith [show 0 ≤ (1 / (2 * γ)) * ‖v_hat t - a‖ ^ 2 +
          (1 / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2 by positivity]
      have hsum : ‖v_hat t - a‖ ^ 2 + ‖a_hat t - v_hat t‖ ^ 2 ≤ 2 * γ * V 0 := by
        have h1 : (1 / (2 * γ)) * (‖v_hat t - a‖ ^ 2 + ‖a_hat t - v_hat t‖ ^ 2) ≤ V 0 := by
          dsimp only [V] at hVt ⊢
          linarith [show 0 ≤ (1 / 2 : ℝ) * s t ^ 2 by positivity]
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * γ)
        have h3 : (2 * γ) * ((1 / (2 * γ)) * (‖v_hat t - a‖ ^ 2 + ‖a_hat t - v_hat t‖ ^ 2)) =
            ‖v_hat t - a‖ ^ 2 + ‖a_hat t - v_hat t‖ ^ 2 := by field_simp [hγ.ne']
        linarith
      have hs_le : |s t| ≤ B₀ := by
        rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt hs2).trans (le_max_left _ _)
      have hv_le : ‖v_hat t - a‖ ≤ B₀ := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖a_hat t - v_hat t‖])).trans
          (le_max_right _ _)
      have hd_le : ‖a_hat t - v_hat t‖ ≤ B₀ := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖v_hat t - a‖])).trans (le_max_right _ _)
      have ha_le : ‖a_hat t - a‖ ≤ B := by
        calc ‖a_hat t - a‖ = ‖(a_hat t - v_hat t) + (v_hat t - a)‖ := by abel_nf
          _ ≤ ‖a_hat t - v_hat t‖ + ‖v_hat t - a‖ := norm_add_le _ _
          _ ≤ B := by dsimp [B]; linarith
      refine ⟨by dsimp [B]; linarith, by dsimp [B]; linarith, ha_le, ?_⟩
      rw [norm_sub_rev]; dsimp [B]; linarith
  have hB_d : 0 ≤ B_d := (norm_nonneg (x_d 0)).trans (hx_d 0 le_rfl)
  obtain ⟨hx_bd, _, hf_bd, hs_lim, hx_lim⟩ :=
    linearSliding_bootstrap hη hsys hB_d hx_d hY_loc hB_nn (fun t ht ↦ (hbd t ht).1)
      hB_nn (fun t ht ↦ (hbd t ht).2.2.1) hs_deriv hs_L2
  exact ⟨⟨B, hB_nn, hbd⟩, hx_bd, hf_bd, hdiff_L2, hs_L2, hf_L2, hs_lim, hx_lim⟩

end CompositeAdaptation

/-! ### 2. Alphatron–Tyukin Equivalence -/

section AlphatronEquivalence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Closed-loop Alphatron weight sequence**: initialized at `0`, updated across a batch of `m`
labeled RKHS feature vectors `(φ i, y i)` with link function `u : ℝ → ℝ` and learning rate `lam` by
`w_i^{t+1} = w_i^t - (lam / m) * (u (∑_j w_j^t ⟪φ j, φ i⟫) - y i)`. -/
@[expose]
noncomputable def alphatronWeight {m : ℕ} (lam : ℝ) (y : Fin m → ℝ) (u : ℝ → ℝ)
    (φ : Fin m → H) : ℕ → Fin m → ℝ
  | 0, _ => 0
  | t + 1, i =>
      let w := alphatronWeight lam y u φ t
      w i - (lam / (m : ℝ)) * (u (∑ j : Fin m, w j * ⟪φ j, φ i⟫) - y i)

/-- Definitional unfolding of `alphatronWeight`. -/
theorem alphatronWeight_def {m : ℕ} (lam : ℝ) (y : Fin m → ℝ) (u : ℝ → ℝ)
    (φ : Fin m → H) (t : ℕ) (i : Fin m) :
    alphatronWeight lam y u φ t i =
      match t with
      | 0 => 0
      | t + 1 =>
          alphatronWeight lam y u φ t i -
            (lam / (m : ℝ)) *
              (u (∑ j : Fin m, alphatronWeight lam y u φ t j * ⟪φ j, φ i⟫) - y i) := by
  cases t <;> rfl

@[simp, grind =]
theorem alphatronWeight_zero {m : ℕ} (lam : ℝ) (y : Fin m → ℝ) (u : ℝ → ℝ)
    (φ : Fin m → H) (i : Fin m) :
    alphatronWeight lam y u φ 0 i = 0 :=
  rfl

@[simp, grind =]
theorem alphatronWeight_succ {m : ℕ} (lam : ℝ) (y : Fin m → ℝ) (u : ℝ → ℝ)
    (φ : Fin m → H) (t : ℕ) (i : Fin m) :
    alphatronWeight lam y u φ (t + 1) i =
      alphatronWeight lam y u φ t i -
        (lam / (m : ℝ)) *
          (u (∑ j : Fin m, alphatronWeight lam y u φ t j * ⟪φ j, φ i⟫) - y i) :=
  rfl

/-- **Alphatron RKHS feature vector** `v_hat^t = ∑_{i=1}^m w_i^t φ(x_i)`. -/
@[expose]
noncomputable def alphatronFeatureVec {m : ℕ} (lam : ℝ) (y : Fin m → ℝ) (u : ℝ → ℝ)
    (φ : Fin m → H) (t : ℕ) : H :=
  ∑ i : Fin m, alphatronWeight lam y u φ t i • φ i

/-- Definitional unfolding of `alphatronFeatureVec`. -/
theorem alphatronFeatureVec_def {m : ℕ} (lam : ℝ) (y : Fin m → ℝ) (u : ℝ → ℝ)
    (φ : Fin m → H) (t : ℕ) :
    alphatronFeatureVec lam y u φ t = ∑ i : Fin m, alphatronWeight lam y u φ t i • φ i :=
  rfl

@[simp, grind =]
theorem alphatronFeatureVec_zero {m : ℕ} (lam : ℝ) (y : Fin m → ℝ) (u : ℝ → ℝ)
    (φ : Fin m → H) :
    alphatronFeatureVec lam y u φ 0 = 0 := by
  simp [alphatronFeatureVec_def]

/-- **Discrete Alphatron kernel representation** (Lemma D.1, label: `lemma:alpha_tyuk`):
for any link function `u : ℝ → ℝ` and RKHS feature vector `φ_x : H`,
`u(⟪v_hat^t, φ_x⟫) = u(∑_i w_i^t ⟪φ(x_i), φ_x⟫)`. -/
theorem alphatron_kernel_representation {m : ℕ} (lam : ℝ) (y : Fin m → ℝ) (u : ℝ → ℝ)
    (φ : Fin m → H) (φ_x : H) (t : ℕ) :
    u ⟪alphatronFeatureVec lam y u φ t, φ_x⟫ =
      u (∑ i : Fin m, alphatronWeight lam y u φ t i * ⟪φ i, φ_x⟫) := by
  congr 1
  simp only [alphatronFeatureVec_def, sum_inner, real_inner_smul_left]

/-- Closed-form cumulative sum for `alphatronWeight` in terms of past prediction errors:
`w_i^t = ∑_{k < t} -(lam / m) * (u ⟪v_hat^k, φ_i⟫ - y_i)`. -/
theorem alphatronWeight_eq_sum {m : ℕ} (lam : ℝ) (y : Fin m → ℝ) (u : ℝ → ℝ)
    (φ : Fin m → H) (t : ℕ) (i : Fin m) :
    alphatronWeight lam y u φ t i =
      ∑ k ∈ Finset.range t,
        -(lam / (m : ℝ)) * (u ⟪alphatronFeatureVec lam y u φ k, φ i⟫ - y i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [alphatronWeight_succ, ih, Finset.sum_range_succ,
      ← alphatron_kernel_representation lam y u φ (φ i) t]
    ring

/-- **Alphatron one-step RKHS feature iteration**:
`v_hat^{t+1} = v_hat^t - ∑_i ((lam / m) * (u ⟪v_hat^t, φ(x_i)⟫ - y_i)) • φ(x_i)`. -/
theorem alphatronFeatureVec_succ {m : ℕ} (lam : ℝ) (y : Fin m → ℝ) (u : ℝ → ℝ)
    (φ : Fin m → H) (t : ℕ) :
    alphatronFeatureVec lam y u φ (t + 1) =
      alphatronFeatureVec lam y u φ t -
        ∑ i : Fin m,
          ((lam / (m : ℝ)) * (u ⟪alphatronFeatureVec lam y u φ t, φ i⟫ - y i)) • φ i := by
  simp only [alphatronFeatureVec_def, alphatronWeight_succ, sub_smul, Finset.sum_sub_distrib,
    ← alphatron_kernel_representation lam y u φ _ t]

/-- Closed-form cumulative expansion of `alphatronFeatureVec` in terms of past prediction errors. -/
theorem alphatronFeatureVec_eq_sum {m : ℕ} (lam : ℝ) (y : Fin m → ℝ) (u : ℝ → ℝ)
    (φ : Fin m → H) (t : ℕ) :
    alphatronFeatureVec lam y u φ t =
      ∑ i : Fin m,
        (∑ k ∈ Finset.range t,
          -(lam / (m : ℝ)) * (u ⟪alphatronFeatureVec lam y u φ k, φ i⟫ - y i)) • φ i := by
  rw [alphatronFeatureVec_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [alphatronWeight_eq_sum]

/-- **Continuous Tyukin integral kernel representation with general gain matrix `P` (Lemma D.1,
label: `lemma:alpha_tyuk`)**:
if `a_hat(0) = 0` and `a_hat'(τ) = (-f̃(τ)) • P α(τ)`, then for any link function `u : ℝ → ℝ`,
`u(⟪α(t), a_hat(t)⟫) = u(∫₀ᵗ (-f̃(τ)) ⟪α(t), P α(τ)⟫ dτ)` (specializing to kernel `lam * ⟪α t, α τ⟫`
when `P = lam • 1`). -/
theorem tyukin_integral_kernel_representation {p : ℕ}
    (u : ℝ → ℝ) (P : Matrix (Fin p) (Fin p) ℝ) {f_tilde : ℝ → ℝ}
    {a_hat α : ℝ → EuclideanSpace ℝ (Fin p)} {t : ℝ} (ht : 0 ≤ t)
    (hinit : a_hat 0 = 0)
    (ha_deriv : ∀ τ ∈ Icc (0 : ℝ) t,
      HasDerivAt a_hat ((-f_tilde τ) • Matrix.toEuclideanLin P (α τ)) τ)
    (hcont : ContinuousOn (fun τ ↦ (-f_tilde τ) • Matrix.toEuclideanLin P (α τ))
      (Icc (0 : ℝ) t)) :
    u ⟪α t, a_hat t⟫ =
      u (∫ τ in (0 : ℝ)..t, (-f_tilde τ) * ⟪α t, Matrix.toEuclideanLin P (α τ)⟫) := by
  congr 1
  have huIcc : uIcc (0 : ℝ) t = Icc (0 : ℝ) t := uIcc_of_le ht
  have hderiv_inner : ∀ τ ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun r ↦ ⟪α t, a_hat r⟫)
        ((-f_tilde τ) * ⟪α t, Matrix.toEuclideanLin P (α τ)⟫) τ := fun τ hτ ↦ by
    rw [huIcc] at hτ
    have h := (innerSL ℝ (α t)).hasFDerivAt.comp_hasDerivAt τ (ha_deriv τ hτ)
    refine h.congr_deriv ?_
    simp [innerSL_apply_apply, inner_smul_right]
  have hint : IntervalIntegrable
      (fun τ ↦ (-f_tilde τ) * ⟪α t, Matrix.toEuclideanLin P (α τ)⟫) volume 0 t := by
    have heq : (fun τ ↦ (-f_tilde τ) * ⟪α t, Matrix.toEuclideanLin P (α τ)⟫) =
        fun τ ↦ ⟪α t, (-f_tilde τ) • Matrix.toEuclideanLin P (α τ)⟫ := by
      ext τ; rw [inner_smul_right]
    rw [heq]
    exact (continuousOn_const.inner hcont).intervalIntegrable_of_Icc ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_inner hint
  rw [hftc, hinit, inner_zero_right, sub_zero]

/-- **Forward-Euler discretization of Tyukin's adaptation law coincides with online Alphatron
(Lemma D.1, label: `lemma:alpha_tyuk`)**:
on a single online datum `(φ 0, y₀)` (`m = 1`, `φ : Fin 1 → H`) with link function `u : ℝ → ℝ`,
scalar gain `P = lam • 1`, and time step `Δt`, the forward-Euler sequence `a_euler : ℕ → H`
initialized at `a_euler 0 = 0` with step
`a_euler (k + 1) = a_euler k - (Δt * (u ⟪a_euler k, φ 0⟫ - y₀)) • (lam • φ 0)`
coincides at every step `k : ℕ` with `alphatronFeatureVec (lam * Δt) (fun _ ↦ y₀) u φ k`. -/
theorem tyukin_euler_eq_alphatron {a_euler : ℕ → H} {φ : Fin 1 → H}
    {u : ℝ → ℝ} {lam Δt y₀ : ℝ}
    (h0 : a_euler 0 = 0)
    (hstep : ∀ k : ℕ,
      a_euler (k + 1) = a_euler k - (Δt * (u ⟪a_euler k, φ 0⟫ - y₀)) • (lam • φ 0))
    (k : ℕ) :
    a_euler k = alphatronFeatureVec (lam * Δt) (fun _ ↦ y₀) u φ k := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    rw [hstep k, ih, alphatronFeatureVec_succ, Fin.sum_univ_one]
    simp only [Nat.cast_one, div_one, smul_smul]
    congr 2
    ring

end AlphatronEquivalence

/-! ### 3. Momentum Algorithm for Nonlinearly Parameterized Systems -/

section NonlinearMomentum

variable {m p : ℕ}

/-- **Momentum algorithm for nonlinearly parameterized adaptive control (Proposition 6.5,
label: `prop:ho_tyukin`)**:
under Tyukin monotonicity (`IsTyukinMonotone f α a D₁`) and uniform-in-time local boundedness
(`IsLocallyBoundedUniformlyInTime f`), consider an `(m + 1)`-st order sliding system `(x, x_d, s)`
with bounded desired trajectory `x_d`, sliding dynamics `s' = -η s + f̃` (`η > 0`), and momentum
adaptation law `v_hat' = -γ f̃ α(x, t)`, `a_hat' = β (1 + μ ‖α(x, t)‖^2) • (v_hat - a_hat)` with
`γ, β > 0` and `μ > γ * D₁ / β`.
Then `(s, v_hat, a_hat, x)` remain bounded, `f̃ ∈ L^∞ ∩ L²`, `a_hat - v_hat ∈ L²`,
`s ∈ L^∞ ∩ L²`, `s(t) → 0`, and `x(t) - x_d(t) → 0`. -/
theorem momentum_tyukin_convergence
    {f : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {α : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → EuclideanSpace ℝ (Fin p)}
    {x x_d : ℝ → EuclideanSpace ℝ (Fin (m + 1))}
    {s : ℝ → ℝ}
    {a_hat v_hat : ℝ → EuclideanSpace ℝ (Fin p)}
    {a : EuclideanSpace ℝ (Fin p)} {lam D₁ η γ β μ B_d : ℝ}
    (hT : IsTyukinMonotone f α a D₁)
    (hη : 0 < η) (hγ : 0 < γ) (hβ : 0 < β)
    (hμ : γ * D₁ / β < μ)
    (hsys : IsSlidingSystem lam x x_d s)
    (hx_d : ∀ t ≥ (0 : ℝ), ‖x_d t‖ ≤ B_d)
    (hf_loc : IsLocallyBoundedUniformlyInTime f)
    (hs_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt s (-η * s t + (f (x t) (a_hat t) t - f (x t) a t)) t)
    (hv_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt v_hat (-(γ * (f (x t) (a_hat t) t - f (x t) a t)) • α (x t) t) t)
    (ha_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt a_hat ((β * (1 + μ * ‖α (x t) t‖ ^ 2)) • (v_hat t - a_hat t)) t)
    (hf_cont : ContinuousOn (fun t ↦ f (x t) (a_hat t) t - f (x t) a t) (Ici (0 : ℝ)))
    (hα_cont : ContinuousOn (fun t ↦ α (x t) t) (Ici (0 : ℝ))) :
    (∃ B ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ),
      |s t| ≤ B ∧ ‖v_hat t - a‖ ≤ B ∧ ‖a_hat t - a‖ ≤ B ∧ ‖a_hat t - v_hat t‖ ≤ B) ∧
    (∃ B_x ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ B_x) ∧
    (∃ B_f ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |f (x t) (a_hat t) t - f (x t) a t| ≤ B_f) ∧
    IntegrableOn (fun t ↦ (f (x t) (a_hat t) t - f (x t) a t) ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ ‖a_hat t - v_hat t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ s t ^ 2) (Ici (0 : ℝ)) volume ∧
    Tendsto s atTop (𝓝 0) ∧
    Tendsto (fun t ↦ x t - x_d t) atTop (𝓝 0) := by
  have hD₁ : 0 < D₁ := hT.1
  have hμ_pos : 0 < μ := (div_pos (mul_pos hγ hD₁) hβ).trans hμ
  set ε : ℝ := 1 - γ * D₁ / (β * μ)
  have hε_pos : 0 < ε := by
    dsimp [ε]
    have hlt : γ * D₁ / (β * μ) < 1 := by
      rw [div_lt_one (mul_pos hβ hμ_pos)]
      nlinarith [(div_lt_iff₀ hβ).mp hμ]
    linarith
  have h1mε_eq : 1 - ε = γ * D₁ / (β * μ) := by dsimp [ε]; ring
  set f_tilde : ℝ → ℝ := fun t ↦ f (x t) (a_hat t) t - f (x t) a t
  set V : ℝ → ℝ := fun τ ↦
    (1 / (2 * γ)) * ‖v_hat τ - a‖ ^ 2 + (1 / (2 * γ)) * ‖a_hat τ - v_hat τ‖ ^ 2
  set V' : ℝ → ℝ := fun t ↦
    -⟪a_hat t - a, α (x t) t⟫ * f_tilde t -
      (β / γ) * (1 + μ * ‖α (x t) t‖ ^ 2) * ‖a_hat t - v_hat t‖ ^ 2 +
      2 * f_tilde t * ⟪a_hat t - v_hat t, α (x t) t⟫
  set g : ℝ → ℝ := fun t ↦
    (ε / D₁) * f_tilde t ^ 2 + (β / γ) * ‖a_hat t - v_hat t‖ ^ 2
  have hV_nn : ∀ t ≥ (0 : ℝ), 0 ≤ V t := fun t _ ↦ by dsimp [V]; positivity
  have hV_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt V (V' t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun τ ↦ (1 / (2 * γ)) * ‖v_hat τ - a‖ ^ 2)
        ((1 / γ) * ⟪v_hat t - a, -(γ * f_tilde t) • α (x t) t⟫) t := by
      simpa using hasDerivAt_inv_two_mul_norm_sq_diff hγ (hv_deriv t ht) (hasDerivAt_const t a)
    have h2 : HasDerivAt (fun τ ↦ (1 / (2 * γ)) * ‖a_hat τ - v_hat τ‖ ^ 2)
        ((1 / γ) * ⟪a_hat t - v_hat t,
          (β * (1 + μ * ‖α (x t) t‖ ^ 2)) • (v_hat t - a_hat t) -
            -(γ * f_tilde t) • α (x t) t⟫) t :=
      hasDerivAt_inv_two_mul_norm_sq_diff hγ (ha_deriv t ht) (hv_deriv t ht)
    refine (h1.fun_add h2).congr_deriv ?_
    have hsplit : v_hat t - a = (a_hat t - a) - (a_hat t - v_hat t) := by abel
    have hneg_va : v_hat t - a_hat t = -(a_hat t - v_hat t) := by abel
    rw [inner_smul_right, inner_sub_right, inner_smul_right, hneg_va, inner_neg_right,
      real_inner_self_eq_norm_sq, inner_smul_right, hsplit, inner_sub_left]
    dsimp [V']; field_simp [hγ.ne']; ring
  have ha_cont : ContinuousOn a_hat (Ici (0 : ℝ)) := fun t ht ↦
    (ha_deriv t ht).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v_hat (Ici (0 : ℝ)) := fun t ht ↦
    (hv_deriv t ht).continuousAt.continuousWithinAt
  have hV'_cont : ContinuousOn V' (Ici (0 : ℝ)) :=
    ((((ha_cont.sub continuousOn_const).inner hα_cont).neg.mul hf_cont).sub
      ((continuousOn_const.mul (continuousOn_const.add
        (continuousOn_const.mul (hα_cont.norm.pow 2)))).mul
        ((ha_cont.sub hv_cont).norm.pow 2))).add
      ((continuousOn_const.mul hf_cont).mul ((ha_cont.sub hv_cont).inner hα_cont))
  have hg_cont : ContinuousOn g (Ici (0 : ℝ)) :=
    (continuousOn_const.mul (hf_cont.pow 2)).add
      (continuousOn_const.mul ((ha_cont.sub hv_cont).norm.pow 2))
  obtain ⟨hV_le, hg_int, _⟩ := lyapunov_nonneg_antitone_and_integrableOn hV_nn hV_deriv
    hV'_cont hg_cont (fun t _ ↦ by dsimp [g]; positivity) fun t _ ↦
      nonlinear_momentum_lyapunov_step (a_hat t - a) (a_hat t - v_hat t) (α (x t) t)
        hD₁ hγ hβ hμ_pos h1mε_eq (hT.sq_div_le_mul_inner (x t) (a_hat t) t)
  have hf_L2 : IntegrableOn (fun t ↦ f_tilde t ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul (div_pos hε_pos hD₁) (hf_cont.pow 2) (fun _ _ ↦ sq_nonneg _)
      (fun t _ ↦ by dsimp [g]; linarith [show 0 ≤ (β / γ) * ‖a_hat t - v_hat t‖ ^ 2 by positivity])
      hg_int
  have hdiff_L2 : IntegrableOn (fun t ↦ ‖a_hat t - v_hat t‖ ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul (div_pos hβ hγ) ((ha_cont.sub hv_cont).norm.pow 2)
      (fun _ _ ↦ sq_nonneg _)
      (fun t _ ↦ by dsimp [g]; linarith [show 0 ≤ (ε / D₁) * f_tilde t ^ 2 by positivity]) hg_int
  set B_p : ℝ := Real.sqrt (2 * γ * V 0)
  have hparam_bd : ∀ t ≥ (0 : ℝ),
      ‖v_hat t - a‖ ≤ B_p ∧ ‖a_hat t - v_hat t‖ ≤ B_p ∧ ‖a_hat t - a‖ ≤ 2 * B_p := fun t ht ↦ by
    have hVt := hV_le t ht
    have hsum : ‖v_hat t - a‖ ^ 2 + ‖a_hat t - v_hat t‖ ^ 2 ≤ 2 * γ * V 0 := by
      have h1 := mul_le_mul_of_nonneg_left hVt (by positivity : (0 : ℝ) ≤ 2 * γ)
      have h2 : (2 * γ) * V t = ‖v_hat t - a‖ ^ 2 + ‖a_hat t - v_hat t‖ ^ 2 := by
        dsimp [V]; field_simp [hγ.ne']
      linarith
    have hv_le : ‖v_hat t - a‖ ≤ B_p := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖a_hat t - v_hat t‖])
    have hd_le : ‖a_hat t - v_hat t‖ ≤ B_p := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖v_hat t - a‖])
    refine ⟨hv_le, hd_le, ?_⟩
    calc ‖a_hat t - a‖ = ‖(a_hat t - v_hat t) + (v_hat t - a)‖ := by abel_nf
      _ ≤ ‖a_hat t - v_hat t‖ + ‖v_hat t - a‖ := norm_add_le _ _
      _ ≤ 2 * B_p := by linarith
  have hB_d : 0 ≤ B_d := (norm_nonneg (x_d 0)).trans (hx_d 0 le_rfl)
  obtain ⟨⟨B_s, hB_s_nn, hs_bd⟩, hx_bd, hf_bd, hs_L2, hs_lim, hx_lim⟩ :=
    errorModel_convergence_of_integrableOn hη hsys hB_d hx_d
      (fun t ht ↦ (hparam_bd t ht).2.2) hf_loc hs_deriv hf_cont hf_L2
  set B : ℝ := max B_s (2 * B_p)
  have hB_nn : 0 ≤ B := le_max_of_le_left hB_s_nn
  have hB_p_nn : 0 ≤ B_p := Real.sqrt_nonneg _
  refine ⟨⟨B, hB_nn, fun t ht ↦ ?_⟩, hx_bd, hf_bd, hf_L2, hdiff_L2, hs_L2, hs_lim, hx_lim⟩
  rcases hparam_bd t ht with ⟨hv_le, hd_le, ha_le⟩
  exact ⟨(hs_bd t ht).trans (le_max_left _ _),
    (hv_le.trans (by linarith)).trans (le_max_right _ _),
    ha_le.trans (le_max_right _ _),
    (hd_le.trans (by linarith)).trans (le_max_right _ _)⟩

end NonlinearMomentum

end Papers.arxiv_1912_13154
