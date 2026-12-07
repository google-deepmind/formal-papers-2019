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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Papers.arxiv_1912_13154.SlidingFilter

/-!
# Elastic-Averaging Adaptation Laws (Slotine–Li and Tyukin Specializations)

This module formalizes Slotine–Li and nonlinearly parameterized Tyukin specializations of the
elastic-averaging framework in Section 7 of Boffi and Slotine, *Implicit Regularization and
Momentum Algorithms in Nonlinearly Parameterized Adaptive Control and Prediction*
(`arXiv:1912.13154v7`). The general local velocity-gradient elastic results stated in Section 7
(Propositions 7.1 and 7.2) are formalized in `ElasticVelocityGradient.lean`.

1. **Elastic Slotine–Li controller (`elastic_slotineLi_convergence`)**:
   for an `(m + 1)`-st order sliding system `(x, x_d, s)` with
   `a_hat' = -s • P Y(x, t) + k (a_bar - a_hat)` and `a_bar' = k (a_hat - a_bar)` (`k > 0`,
   `P = Pᵀ > 0`), the Lyapunov function
   `V = (1/2) (s^2 + (a_hat - a)ᵀ P⁻¹ (a_hat - a) + (a_bar - a)ᵀ P⁻¹ (a_bar - a))` has derivative
   `V' = -η s^2 - k (a_hat - a_bar)ᵀ P⁻¹ (a_hat - a_bar)`. Coupled with
   `linearSliding_bootstrap`, `(s, a_hat, a_bar, x)` remain bounded, `f̃ ∈ L^∞`, `s ∈ L^∞ ∩ L²`,
   `a_hat - a_bar ∈ L²`, `s(t) → 0`, and `x(t) - x_d(t) → 0`.
2. **Elastic Tyukin nonlinear adaptation law (`elastic_tyukin_convergence`)**:
   under Tyukin monotonicity (Assumption 2.2) and uniform-in-time local boundedness
   (Assumption 2.1), for `a_hat' = -f̃ • P α(x, t) + k (a_bar - a_hat)` and
   `a_bar' = k (a_hat - a_bar)`, the Lyapunov function
   `V = (1/2) ((a_hat - a)ᵀ P⁻¹ (a_hat - a) + (a_bar - a)ᵀ P⁻¹ (a_bar - a))` satisfies
   `V' ≤ -(1 / D₁) f̃^2 - k (a_hat - a_bar)ᵀ P⁻¹ (a_hat - a_bar)`. Coupled with
   `errorModel_convergence_of_integrableOn` (Lemma C.2), `(s, a_hat, a_bar, x)` remain bounded,
   `f̃ ∈ L^∞ ∩ L²`, `a_hat - a_bar ∈ L²`, `s ∈ L^∞ ∩ L²`, `s(t) → 0`, and `x(t) - x_d(t) → 0`.
3. **Higher-order elastic coupling in `a_hat` (`elastic_higherOrder_a_convergence`)**:
   for `v_hat' = -γ f̃ α(x, t)`, `a_hat' = β N (v_hat - a_hat) + k β N (a_bar - a_hat)`, and
   `a_bar' = k β N (a_hat - a_bar)` with `N = 1 + μ ‖α(x, t)‖^2`, `1/3 ≤ k < 1`, and
   `μ > 2 D₁ γ / (β (1 - k))` (including `a_hat - a_bar ∈ L²` at the boundary `k = 1/3` via a
   perturbed Lyapunov weight `1 + δ` on `‖a_bar - a_hat‖^2`).
4. **Higher-order elastic coupling in `v_hat` (`elastic_higherOrder_v_convergence`)**:
   for `v_hat' = -γ f̃ α(x, t) + ρ (v_bar - v_hat)`, `v_bar' = ρ (v_hat - v_bar)`, and
   `a_hat' = β N (v_hat - a_hat)` with `0 < ρ < 2 β` and `μ > γ D₁ / β`.
5. **Higher-order elastic coupling in both `a_hat` and `v_hat`
   (`elastic_higherOrder_av_convergence`)**:
   with `0 < ρ < β (1 - k)`, `1/3 ≤ k < 1`, and `μ > 2 γ D₁ / (β (1 - k))`, together with a
   concrete non-degenerate boundary witness `elastic_higherOrder_av_witness` at `k = 1/3`.

All declarations live in `namespace Papers.arxiv_1912_13154`.

## Main declarations

- `elastic_slotineLi_convergence`: elastic Slotine–Li controller.
- `elastic_tyukin_convergence`: first-order elastic Tyukin law.
- `elastic_higherOrder_a_convergence`: higher-order elastic coupling in `a_hat`.
- `elastic_higherOrder_v_convergence`: higher-order elastic coupling in `v_hat`.
- `elastic_higherOrder_av_convergence`: higher-order elastic coupling in both `a_hat` and `v_hat`.
- `elastic_higherOrder_av_witness`: non-degenerate nonlinear intended-domain witness at `k = 1 / 3`.

## Source correspondence

These theorems formalize Slotine–Li and nonlinearly parameterized Tyukin companions to Section 7
of `arXiv:1912.13154v7` (see `ElasticVelocityGradient.lean` for Section 7 Propositions 7.1–7.2).
-/

public section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_1912_13154

section Helpers

private lemma two_mul_cross_f_le {p : ℕ}
    (u αv : EuclideanSpace ℝ (Fin p)) {ft c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hprod : c₁ * c₂ = 1) :
    2 * ft * ⟪u, αv⟫ ≤ c₁ * ft ^ 2 + c₂ * (‖u‖ * ‖αv‖) ^ 2 := by
  have hCS : 2 * ft * ⟪u, αv⟫ ≤ 2 * |ft| * (‖u‖ * ‖αv‖) := by
    have h1 : ft * ⟪u, αv⟫ ≤ |ft| * |⟪u, αv⟫| := by
      rw [← abs_mul]; exact le_abs_self _
    have h2 := abs_real_inner_le_norm u αv
    nlinarith [abs_nonneg ft]
  have hsq : 0 ≤ (c₁ * |ft| - ‖u‖ * ‖αv‖) ^ 2 := sq_nonneg _
  have hmul : c₁ * (2 * |ft| * (‖u‖ * ‖αv‖)) ≤
      c₁ * (c₁ * ft ^ 2 + c₂ * (‖u‖ * ‖αv‖) ^ 2) := by
    have hr : c₁ * (c₁ * ft ^ 2 + c₂ * (‖u‖ * ‖αv‖) ^ 2) =
        c₁ ^ 2 * ft ^ 2 + (‖u‖ * ‖αv‖) ^ 2 := by
      calc c₁ * (c₁ * ft ^ 2 + c₂ * (‖u‖ * ‖αv‖) ^ 2)
          = c₁ ^ 2 * ft ^ 2 + (c₁ * c₂) * (‖u‖ * ‖αv‖) ^ 2 := by ring
        _ = c₁ ^ 2 * ft ^ 2 + (‖u‖ * ‖αv‖) ^ 2 := by rw [hprod, one_mul]
    have habs : |ft| ^ 2 = ft ^ 2 := sq_abs _
    rw [hr]; nlinarith
  exact hCS.trans (le_of_mul_le_mul_left hmul hc₁)

private lemma norm_le_of_sq_le {p : ℕ} (w : EuclideanSpace ℝ (Fin p)) {S B : ℝ}
    (hw2 : ‖w‖ ^ 2 ≤ S) (hSB : Real.sqrt S ≤ B) :
    ‖w‖ ≤ B := by
  rw [← Real.sqrt_sq (norm_nonneg w)]
  exact (Real.sqrt_le_sqrt hw2).trans hSB

private lemma elastic_u_coeff_split {β γ k δ c_u μ α_n N_t u : ℝ}
    (hk : k ≠ 0) (hγ : γ ≠ 0)
    (hcu : c_u = 1 - k - δ / (2 * k))
    (hN : N_t = 1 + μ * α_n ^ 2) :
    (β * N_t / γ) * u ^ 2 - (k * β * N_t / γ) * (u ^ 2 / 2) -
      (β * N_t / γ) * (u ^ 2 / 2) - (δ * β * N_t / γ) * ((1 / (4 * k)) * u ^ 2) =
      (β * c_u / (2 * γ)) * u ^ 2 + (β * c_u * μ / (2 * γ)) * (u * α_n) ^ 2 := by
  rw [hcu, hN]
  field_simp [hk, hγ]
  ring

private lemma elastic_vw_part_le {p : ℕ}
    (a_hat_t v_hat_t v_bar_t : EuclideanSpace ℝ (Fin p)) {ρ γ : ℝ}
    (hρ : 0 < ρ) (hγ : 0 < γ) :
    -(ρ / γ) * ‖v_hat_t - v_bar_t‖ ^ 2 -
        (ρ / γ) * ⟪a_hat_t - v_hat_t, v_bar_t - v_hat_t⟫ ≤
      -(ρ / (2 * γ)) * ‖v_hat_t - v_bar_t‖ ^ 2 +
        (ρ / (2 * γ)) * ‖a_hat_t - v_hat_t‖ ^ 2 := by
  set u := ‖a_hat_t - v_hat_t‖
  set w := ‖v_hat_t - v_bar_t‖
  have h1 : -⟪a_hat_t - v_hat_t, v_bar_t - v_hat_t⟫ ≤ u * w := by
    have hcs := abs_real_inner_le_norm (a_hat_t - v_hat_t) (v_bar_t - v_hat_t)
    rw [norm_sub_rev v_bar_t v_hat_t] at hcs
    exact (neg_le_abs _).trans hcs
  have h2 : u * w ≤ (u ^ 2 + w ^ 2) / 2 := by nlinarith [sq_nonneg (u - w)]
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (div_pos hρ hγ).le
  have heq : (ρ / γ) * ((u ^ 2 + w ^ 2) / 2) =
      (ρ / (2 * γ)) * u ^ 2 + (ρ / (2 * γ)) * w ^ 2 := by ring
  have hw_eq : -(ρ / γ) * w ^ 2 + (ρ / (2 * γ)) * w ^ 2 = -(ρ / (2 * γ)) * w ^ 2 := by ring
  dsimp only [u, w] at h3 heq hw_eq
  linarith

private lemma elastic_uv_part_le {p : ℕ}
    (a_hat_t a_bar_t v_hat_t α_t : EuclideanSpace ℝ (Fin p))
    {β γ k δ μ c_u c_v N_t : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hk : 0 < k) (hδ : 0 < δ) (hμ : 0 ≤ μ) (hcv : 0 < c_v)
    (hcu_eq : c_u = 1 - k - δ / (2 * k))
    (hcv_eq : c_v = 3 * k - 1 + 2 * δ * k)
    (hN_eq : N_t = 1 + μ * ‖α_t‖ ^ 2) :
    -(β * N_t / γ) * ‖a_hat_t - v_hat_t‖ ^ 2 -
        ((1 + δ) * 2 * k * β * N_t / γ) * ‖a_hat_t - a_bar_t‖ ^ 2 +
        ((1 + δ) * β * N_t / γ) * ⟪a_hat_t - a_bar_t, v_hat_t - a_hat_t⟫ +
        (k * β * N_t / γ) * ⟪a_hat_t - v_hat_t, a_bar_t - a_hat_t⟫ ≤
      -(β * c_u / (2 * γ)) * ‖a_hat_t - v_hat_t‖ ^ 2 -
        (β * c_u * μ / (2 * γ)) * (‖a_hat_t - v_hat_t‖ * ‖α_t‖) ^ 2 -
        (β * c_v / (2 * γ)) * ‖a_hat_t - a_bar_t‖ ^ 2 := by
  have hN_ge : 1 ≤ N_t := by rw [hN_eq]; linarith [show 0 ≤ μ * ‖α_t‖ ^ 2 by positivity]
  have hN_pos : 0 < N_t := zero_lt_one.trans_le hN_ge
  set u := ‖a_hat_t - v_hat_t‖
  set v := ‖a_hat_t - a_bar_t‖
  have hcross_uv : ⟪a_hat_t - v_hat_t, a_bar_t - a_hat_t⟫ ≤ (u ^ 2 + v ^ 2) / 2 := by
    have h1 : ⟪a_hat_t - v_hat_t, a_bar_t - a_hat_t⟫ ≤ u * v := by
      have hcs := abs_real_inner_le_norm (a_hat_t - v_hat_t) (a_bar_t - a_hat_t)
      rw [norm_sub_rev a_bar_t a_hat_t] at hcs
      exact (le_abs_self _).trans hcs
    nlinarith [sq_nonneg (u - v)]
  have hcross_vu1 : ⟪a_hat_t - a_bar_t, v_hat_t - a_hat_t⟫ ≤ (u ^ 2 + v ^ 2) / 2 := by
    have h1 : ⟪a_hat_t - a_bar_t, v_hat_t - a_hat_t⟫ ≤ v * u := by
      have hcs := abs_real_inner_le_norm (a_hat_t - a_bar_t) (v_hat_t - a_hat_t)
      rw [norm_sub_rev v_hat_t a_hat_t] at hcs
      exact (le_abs_self _).trans hcs
    nlinarith [sq_nonneg (u - v)]
  have hcross_vu_δ : ⟪a_hat_t - a_bar_t, v_hat_t - a_hat_t⟫ ≤
      (1 / (4 * k)) * u ^ 2 + k * v ^ 2 := by
    have h1 : ⟪a_hat_t - a_bar_t, v_hat_t - a_hat_t⟫ ≤ u * v := by
      have hcs := abs_real_inner_le_norm (a_hat_t - a_bar_t) (v_hat_t - a_hat_t)
      rw [norm_sub_rev v_hat_t a_hat_t, mul_comm] at hcs
      exact (le_abs_self _).trans hcs
    have h2 : 4 * k * (u * v) ≤ 4 * k * ((1 / (4 * k)) * u ^ 2 + k * v ^ 2) := by
      have hr : 4 * k * ((1 / (4 * k)) * u ^ 2 + k * v ^ 2) = u ^ 2 + 4 * k ^ 2 * v ^ 2 := by
        calc 4 * k * ((1 / (4 * k)) * u ^ 2 + k * v ^ 2)
            = (4 * k * (1 / (4 * k))) * u ^ 2 + 4 * k ^ 2 * v ^ 2 := by ring
          _ = u ^ 2 + 4 * k ^ 2 * v ^ 2 := by rw [mul_one_div_cancel (by positivity), one_mul]
      rw [hr]; nlinarith [sq_nonneg (u - 2 * k * v)]
    exact h1.trans (le_of_mul_le_mul_left h2 (by positivity))
  have hcomb1 := mul_le_mul_of_nonneg_left hcross_uv
    (show (0 : ℝ) ≤ k * β * N_t / γ by positivity)
  have hcomb23 : ((1 + δ) * β * N_t / γ) * ⟪a_hat_t - a_bar_t, v_hat_t - a_hat_t⟫ ≤
      (β * N_t / γ) * ((u ^ 2 + v ^ 2) / 2) +
        (δ * β * N_t / γ) * ((1 / (4 * k)) * u ^ 2 + k * v ^ 2) := by
    have hcomb2 := mul_le_mul_of_nonneg_left hcross_vu1
      (show (0 : ℝ) ≤ β * N_t / γ by positivity)
    have hcomb3 := mul_le_mul_of_nonneg_left hcross_vu_δ
      (show (0 : ℝ) ≤ δ * β * N_t / γ by positivity)
    have hsplit_1δ : ((1 + δ) * β * N_t / γ) * ⟪a_hat_t - a_bar_t, v_hat_t - a_hat_t⟫ =
        (β * N_t / γ) * ⟪a_hat_t - a_bar_t, v_hat_t - a_hat_t⟫ +
          (δ * β * N_t / γ) * ⟪a_hat_t - a_bar_t, v_hat_t - a_hat_t⟫ := by ring
    linarith
  have hN_split_u := elastic_u_coeff_split (β := β) (u := u) hk.ne' hγ.ne' hcu_eq hN_eq
  have hN_split_v : ((1 + δ) * 2 * k * β * N_t / γ) * v ^ 2 -
      (k * β * N_t / γ) * (v ^ 2 / 2) - (β * N_t / γ) * (v ^ 2 / 2) -
      (δ * β * N_t / γ) * (k * v ^ 2) =
      (β * N_t * c_v / (2 * γ)) * v ^ 2 := by
    rw [hcv_eq]; ring
  have hv_ge : (β * c_v / (2 * γ)) * v ^ 2 ≤ (β * N_t * c_v / (2 * γ)) * v ^ 2 := by
    have h1 : β * c_v / (2 * γ) ≤ β * N_t * c_v / (2 * γ) :=
      calc β * c_v / (2 * γ)
          = 1 * (β * c_v / (2 * γ)) := (one_mul _).symm
        _ ≤ N_t * (β * c_v / (2 * γ)) := mul_le_mul_of_nonneg_right hN_ge (by positivity)
        _ = β * N_t * c_v / (2 * γ) := by ring
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg v)
  have halg : -(β * N_t / γ) * u ^ 2 - ((1 + δ) * 2 * k * β * N_t / γ) * v ^ 2 +
      ((β * N_t / γ) * ((u ^ 2 + v ^ 2) / 2) +
        (δ * β * N_t / γ) * ((1 / (4 * k)) * u ^ 2 + k * v ^ 2)) +
      (k * β * N_t / γ) * ((u ^ 2 + v ^ 2) / 2) =
      -((β * c_u / (2 * γ)) * u ^ 2 +
        (β * c_u * μ / (2 * γ)) * (u * ‖α_t‖) ^ 2) -
        (β * N_t * c_v / (2 * γ)) * v ^ 2 := by
    rw [← hN_split_u, ← hN_split_v]; ring
  linarith [hcomb1, hcomb23, halg, hv_ge]

private lemma elastic_f_part_le {p : ℕ}
    (ea uv α_t : EuclideanSpace ℝ (Fin p)) {ft D₁ ε c₂ : ℝ}
    (hD₁ : 0 < D₁) (h1mε : 0 < 1 - ε)
    (htyuk : (1 / D₁) * ft ^ 2 ≤ ⟪ea, α_t⟫ * ft)
    (hprod : ((1 - ε) / D₁) * c₂ = 1) :
    -⟪ea, α_t⟫ * ft + 2 * ft * ⟪uv, α_t⟫ ≤
      -(ε / D₁) * ft ^ 2 + c₂ * (‖uv‖ * ‖α_t‖) ^ 2 := by
  have hsq_f : 2 * ft * ⟪uv, α_t⟫ ≤ ((1 - ε) / D₁) * ft ^ 2 + c₂ * (‖uv‖ * ‖α_t‖) ^ 2 :=
    two_mul_cross_f_le uv α_t (div_pos h1mε hD₁) hprod
  have hsplit : (1 / D₁) * ft ^ 2 = (ε / D₁) * ft ^ 2 + ((1 - ε) / D₁) * ft ^ 2 := by ring
  linarith

private lemma elastic_av_params {D₁ γ β ρ k μ : ℝ}
    (hD₁ : 0 < D₁) (hγ : 0 < γ) (hβ : 0 < β)
    (hk_lo : (1 / 3 : ℝ) ≤ k) (hk_hi : k < 1)
    (hρ_hi : ρ < β * (1 - k))
    (hμ : 2 * γ * D₁ / (β * (1 - k)) < μ) :
    ∃ (δ c_u c_v ε : ℝ),
      0 < δ ∧ 0 < c_u ∧ 0 < c_v ∧ 0 < ε ∧ 0 < 1 - ε ∧ 0 < β * c_u - ρ ∧ 0 < μ ∧
      c_u = 1 - k - δ / (2 * k) ∧
      c_v = 3 * k - 1 + 2 * δ * k ∧
      ((1 - ε) / D₁) * (β * c_u * μ / (2 * γ)) = 1 := by
  have h1mk : 0 < 1 - k := sub_pos.mpr hk_hi
  have h3km1 : 0 ≤ 3 * k - 1 := by linarith
  have hk_pos : 0 < k := by linarith
  have hμ_pos : 0 < μ := (div_pos (by positivity) (mul_pos hβ h1mk)).trans hμ
  have hgap1 : 0 < (1 - k) - 2 * γ * D₁ / (β * μ) := by
    rw [sub_pos, div_lt_iff₀ (mul_pos hβ hμ_pos)]
    have h1 := (div_lt_iff₀ (mul_pos hβ h1mk)).mp hμ
    nlinarith
  have hgap2 : 0 < (1 - k) - ρ / β := by
    rw [sub_pos, div_lt_iff₀ hβ]; linarith
  obtain ⟨η_gap, hgap_pos, hgap_le1, hgap_le2⟩ :
      ∃ g > 0, g ≤ (1 - k) - 2 * γ * D₁ / (β * μ) ∧ g ≤ (1 - k) - ρ / β :=
    ⟨min ((1 - k) - 2 * γ * D₁ / (β * μ)) ((1 - k) - ρ / β), lt_min hgap1 hgap2,
      min_le_left _ _, min_le_right _ _⟩
  let δ : ℝ := k * η_gap
  have hδ_pos : 0 < δ := mul_pos hk_pos hgap_pos
  let c_u : ℝ := (1 - k) - η_gap / 2
  have hcu_eq : c_u = 1 - k - δ / (2 * k) := by
    dsimp [c_u, δ]; field_simp [hk_pos.ne']
  have hcu_gt_μ : 2 * γ * D₁ / (β * μ) < c_u := by dsimp [c_u]; linarith
  have hcu_pos : 0 < c_u := (div_pos (by positivity) (mul_pos hβ hμ_pos)).trans hcu_gt_μ
  have hβcu_ρ : 0 < β * c_u - ρ := by
    have hgt : ρ / β < c_u := by dsimp [c_u]; linarith
    have h1 := (div_lt_iff₀ hβ).mp hgt
    linarith
  let c_v : ℝ := 3 * k - 1 + 2 * δ * k
  have hcv_pos : 0 < c_v := by dsimp [c_v]; positivity
  let ε : ℝ := 1 - 2 * γ * D₁ / (β * c_u * μ)
  have hε_pos : 0 < ε := by
    dsimp [ε]
    rw [sub_pos, div_lt_one (by positivity)]
    have h1 := (div_lt_iff₀ (mul_pos hβ hμ_pos)).mp hcu_gt_μ
    nlinarith
  have h1mε_eq : 1 - ε = 2 * γ * D₁ / (β * c_u * μ) := by dsimp [ε]; ring
  have h1mε_pos : 0 < 1 - ε := by rw [h1mε_eq]; positivity
  have hprod : ((1 - ε) / D₁) * (β * c_u * μ / (2 * γ)) = 1 := by
    rw [h1mε_eq]; field_simp [hD₁.ne', hβ.ne', hcu_pos.ne', hμ_pos.ne', hγ.ne']
  exact ⟨δ, c_u, c_v, ε, hδ_pos, hcu_pos, hcv_pos, hε_pos, h1mε_pos, hβcu_ρ, hμ_pos,
    hcu_eq, rfl, hprod⟩

private lemma elastic_sublevel_bounds {p : ℕ}
    (v_hat_t v_bar_t a_hat_t a_bar_t a : EuclideanSpace ℝ (Fin p)) {γ δ V₀ B_p : ℝ}
    (hγ : 0 < γ) (hδ : 0 ≤ δ) (hBp : B_p = Real.sqrt (2 * γ * V₀))
    (hV : (1 / (2 * γ)) * (‖v_hat_t - a‖ ^ 2 + ‖v_bar_t - a‖ ^ 2 +
      ‖a_hat_t - v_hat_t‖ ^ 2 + (1 + δ) * ‖a_bar_t - a_hat_t‖ ^ 2) ≤ V₀) :
    ‖v_hat_t - a‖ ≤ B_p ∧ ‖v_bar_t - a‖ ≤ B_p ∧
      ‖a_hat_t - v_hat_t‖ ≤ B_p ∧ ‖v_hat_t - a_hat_t‖ ≤ B_p ∧ ‖a_bar_t - a_hat_t‖ ≤ B_p ∧
      ‖a_hat_t - a‖ ≤ 2 * B_p ∧ ‖a_bar_t - a‖ ≤ 3 * B_p := by
  subst hBp
  have hsum : ‖v_hat_t - a‖ ^ 2 + ‖v_bar_t - a‖ ^ 2 +
      ‖a_hat_t - v_hat_t‖ ^ 2 + ‖a_bar_t - a_hat_t‖ ^ 2 ≤ 2 * γ * V₀ := by
    have h1 := mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ 2 * γ)
    have h2 : (2 * γ) * ((1 / (2 * γ)) * (‖v_hat_t - a‖ ^ 2 + ‖v_bar_t - a‖ ^ 2 +
        ‖a_hat_t - v_hat_t‖ ^ 2 + (1 + δ) * ‖a_bar_t - a_hat_t‖ ^ 2)) =
        ‖v_hat_t - a‖ ^ 2 + ‖v_bar_t - a‖ ^ 2 +
          ‖a_hat_t - v_hat_t‖ ^ 2 + (1 + δ) * ‖a_bar_t - a_hat_t‖ ^ 2 := by
      field_simp [hγ.ne']
    linarith [show 0 ≤ δ * ‖a_bar_t - a_hat_t‖ ^ 2 by positivity]
  have hn1 := sq_nonneg ‖v_hat_t - a‖
  have hn2 := sq_nonneg ‖v_bar_t - a‖
  have hn3 := sq_nonneg ‖a_hat_t - v_hat_t‖
  have hn4 := sq_nonneg ‖a_bar_t - a_hat_t‖
  have hv_le := norm_le_of_sq_le (S := 2 * γ * V₀) (v_hat_t - a) (by linarith) le_rfl
  have hvb_le := norm_le_of_sq_le (S := 2 * γ * V₀) (v_bar_t - a) (by linarith) le_rfl
  have hav_le := norm_le_of_sq_le (S := 2 * γ * V₀) (a_hat_t - v_hat_t) (by linarith) le_rfl
  have hva_le : ‖v_hat_t - a_hat_t‖ ≤ Real.sqrt (2 * γ * V₀) := by
    rwa [norm_sub_rev]
  have hab_le := norm_le_of_sq_le (S := 2 * γ * V₀) (a_bar_t - a_hat_t) (by linarith) le_rfl
  have ha_le : ‖a_hat_t - a‖ ≤ 2 * Real.sqrt (2 * γ * V₀) := by
    calc ‖a_hat_t - a‖ = ‖(a_hat_t - v_hat_t) + (v_hat_t - a)‖ := by abel_nf
      _ ≤ ‖a_hat_t - v_hat_t‖ + ‖v_hat_t - a‖ := norm_add_le _ _
      _ ≤ 2 * Real.sqrt (2 * γ * V₀) := by linarith
  have habar_le : ‖a_bar_t - a‖ ≤ 3 * Real.sqrt (2 * γ * V₀) := by
    calc ‖a_bar_t - a‖ = ‖(a_bar_t - a_hat_t) + (a_hat_t - a)‖ := by abel_nf
      _ ≤ ‖a_bar_t - a_hat_t‖ + ‖a_hat_t - a‖ := norm_add_le _ _
      _ ≤ 3 * Real.sqrt (2 * γ * V₀) := by linarith
  exact ⟨hv_le, hvb_le, hav_le, hva_le, hab_le, ha_le, habar_le⟩

private lemma hasDerivAt_av_lyapunov {p : ℕ}
    {a_hat a_bar v_hat v_bar : ℝ → EuclideanSpace ℝ (Fin p)}
    {a α_t : EuclideanSpace ℝ (Fin p)} {γ β ρ k δ N_t ft t : ℝ} (hγ : 0 < γ)
    (hv : HasDerivAt v_hat (-(γ * ft) • α_t + ρ • (v_bar t - v_hat t)) t)
    (hvbar : HasDerivAt v_bar (ρ • (v_hat t - v_bar t)) t)
    (ha : HasDerivAt a_hat ((β * N_t) • (v_hat t - a_hat t) +
      (k * β * N_t) • (a_bar t - a_hat t)) t)
    (habar : HasDerivAt a_bar ((k * β * N_t) • (a_hat t - a_bar t)) t) :
    HasDerivAt (fun τ ↦ (1 / (2 * γ)) * (‖v_hat τ - a‖ ^ 2 + ‖v_bar τ - a‖ ^ 2 +
        ‖a_hat τ - v_hat τ‖ ^ 2 + (1 + δ) * ‖a_bar τ - a_hat τ‖ ^ 2))
      (-⟪a_hat t - a, α_t⟫ * ft - (β * N_t / γ) * ‖a_hat t - v_hat t‖ ^ 2 -
        ((1 + δ) * 2 * k * β * N_t / γ) * ‖a_hat t - a_bar t‖ ^ 2 +
        2 * ft * ⟪a_hat t - v_hat t, α_t⟫ +
        ((1 + δ) * β * N_t / γ) * ⟪a_hat t - a_bar t, v_hat t - a_hat t⟫ +
        (k * β * N_t / γ) * ⟪a_hat t - v_hat t, a_bar t - a_hat t⟫ -
        (ρ / γ) * ‖v_hat t - v_bar t‖ ^ 2 -
        (ρ / γ) * ⟪a_hat t - v_hat t, v_bar t - v_hat t⟫) t := by
  have h1 := hasDerivAt_norm_sq (w := fun τ ↦ v_hat τ - a) (hv.fun_sub (hasDerivAt_const t a))
  have h2 := hasDerivAt_norm_sq (w := fun τ ↦ v_bar τ - a) (hvbar.fun_sub (hasDerivAt_const t a))
  have h3 := hasDerivAt_norm_sq (w := fun τ ↦ a_hat τ - v_hat τ) (ha.fun_sub hv)
  have h4 := (hasDerivAt_norm_sq (w := fun τ ↦ a_bar τ - a_hat τ)
    (habar.fun_sub ha)).const_mul (1 + δ)
  refine ((((h1.fun_add h2).fun_add h3).fun_add h4).const_mul (1 / (2 * γ))).congr_deriv ?_
  set ea := a_hat t - a
  set uv := a_hat t - v_hat t
  set ab := a_hat t - a_bar t
  set vb := v_hat t - v_bar t
  have hv_a : v_hat t - a = ea - uv := by dsimp [ea, uv]; abel
  have hvbar_a : v_bar t - a = (ea - uv) - vb := by dsimp [ea, uv, vb]; abel
  have hneg_uv : v_hat t - a_hat t = -uv := by dsimp [uv]; abel
  have hneg_ab : a_bar t - a_hat t = -ab := by dsimp [ab]; abel
  have hneg_vb : v_bar t - v_hat t = -vb := by dsimp [vb]; abel
  rw [sub_zero, sub_zero, hv_a, hvbar_a, hneg_uv, hneg_ab, hneg_vb]
  simp only [inner_sub_left, inner_neg_left, inner_add_right, inner_sub_right,
    inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm uv ab]
  field_simp [hγ.ne']; ring

end Helpers

/-! ### 1. First-Order Elastic Adaptation Laws -/

section FirstOrderElastic

variable {m p : ℕ}

/-- **Elastic Slotine–Li adaptation law**:
for an `(m + 1)`-st order sliding system `(x, x_d, s)` with bounded desired trajectory `x_d`,
locally bounded regressor `Y`, sliding dynamics `s' = -η s + ⟪Y(x, t), a_hat - a⟫`, and elastic
adaptation law `a_hat' = -s • P Y(x, t) + k (a_bar - a_hat)`, `a_bar' = k (a_hat - a_bar)` with
`η, k > 0` and symmetric positive-definite `P`, the Lyapunov function
`V = (1/2) (s^2 + quadForm P⁻¹ (a_hat - a) + quadForm P⁻¹ (a_bar - a))` has derivative
`V' = -η s^2 - k * quadForm P⁻¹ (a_hat - a_bar)`.
Hence `(s, a_hat, a_bar, x)` remain bounded, `⟪Y(x, t), a_hat - a⟫ ∈ L^∞`, `s ∈ L^∞ ∩ L²`,
`a_hat - a_bar ∈ L²`, `s(t) → 0`, and `x(t) - x_d(t) → 0`. -/
theorem elastic_slotineLi_convergence
    {lam η k B_d : ℝ}
    {x x_d : ℝ → EuclideanSpace ℝ (Fin (m + 1))}
    {s : ℝ → ℝ}
    {Y : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → EuclideanSpace ℝ (Fin p)}
    {a_hat a_bar : ℝ → EuclideanSpace ℝ (Fin p)}
    {P : Matrix (Fin p) (Fin p) ℝ}
    {a : EuclideanSpace ℝ (Fin p)}
    (hη : 0 < η) (hk : 0 < k)
    (hP : P.PosDef)
    (hsys : IsSlidingSystem lam x x_d s)
    (hx_d : ∀ t ≥ (0 : ℝ), ‖x_d t‖ ≤ B_d)
    (hY_loc : IsRegressorLocallyBounded Y)
    (hs_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt s (-η * s t + ⟪Y (x t) t, a_hat t - a⟫) t)
    (ha_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt a_hat
      (-(s t • Matrix.toEuclideanLin P (Y (x t) t)) + k • (a_bar t - a_hat t)) t)
    (habar_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt a_bar (k • (a_hat t - a_bar t)) t) :
    (∃ B ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |s t| ≤ B ∧ ‖a_hat t - a‖ ≤ B ∧ ‖a_bar t - a‖ ≤ B) ∧
    (∃ B_x ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ B_x) ∧
    (∃ B_f ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |⟪Y (x t) t, a_hat t - a⟫| ≤ B_f) ∧
    IntegrableOn (fun t ↦ s t ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ ‖a_hat t - a_bar t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    Tendsto s atTop (𝓝 0) ∧
    Tendsto (fun t ↦ x t - x_d t) atTop (𝓝 0) := by
  have hPinv_pd : P⁻¹.PosDef := hP.inv
  have hPinv_P : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP.det_pos.ne')
  have hPinv_sym : (P⁻¹)ᵀ = P⁻¹ := by simpa [Matrix.IsHermitian] using hPinv_pd.isHermitian
  obtain ⟨cP, hcP_pos, hcP⟩ := exists_pos_mul_norm_sq_le_quadForm hPinv_pd
  set V : ℝ → ℝ := fun τ ↦
    (1 / 2 : ℝ) * s τ ^ 2 + (1 / 2 : ℝ) * quadForm P⁻¹ (a_hat τ - a) +
      (1 / 2 : ℝ) * quadForm P⁻¹ (a_bar τ - a)
  set g : ℝ → ℝ := fun t ↦ η * s t ^ 2 + k * quadForm P⁻¹ (a_hat t - a_bar t)
  have hV_nn : ∀ t ≥ (0 : ℝ), 0 ≤ V t := fun t _ ↦ by
    have h1 := quadForm_nonneg hPinv_pd.posSemidef (a_hat t - a)
    have h2 := quadForm_nonneg hPinv_pd.posSemidef (a_bar t - a)
    dsimp [V]; positivity
  have hV_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt V (-g t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * s τ ^ 2)
        (s t * (-η * s t + ⟪Y (x t) t, a_hat t - a⟫)) t := by
      refine (((hs_deriv t ht).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv ?_; ring
    have h2 := hasDerivAt_half_quadForm hPinv_sym ((ha_deriv t ht).sub_const a)
    have h3 := hasDerivAt_half_quadForm hPinv_sym ((habar_deriv t ht).sub_const a)
    refine ((h1.fun_add h2).fun_add h3).congr_deriv ?_
    have hlin : (EuclideanSpace.equiv (Fin p) ℝ).symm
        (P⁻¹.mulVec (-(s t • Matrix.toEuclideanLin P (Y (x t) t)) +
          k • (a_bar t - a_hat t)).ofLp) =
        (-s t) • Y (x t) t - k • (EuclideanSpace.equiv (Fin p) ℝ).symm
          (P⁻¹.mulVec (a_hat t - a_bar t).ofLp) := by
      ext i
      change (P⁻¹ *ᵥ (-(s t • (P *ᵥ (Y (x t) t).ofLp)) + k • (a_bar t - a_hat t).ofLp)) i =
        (-s t) * (Y (x t) t).ofLp i - k * (P⁻¹ *ᵥ (a_hat t - a_bar t).ofLp) i
      have hba : (a_bar t - a_hat t).ofLp = -(a_hat t - a_bar t).ofLp := by
        ext j; simp [Pi.sub_apply]
      rw [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, hPinv_P, Matrix.one_mulVec, hba, Matrix.mulVec_neg]
      simp [Pi.add_apply, Pi.neg_apply, Pi.smul_apply]; ring
    have hlin2 : (EuclideanSpace.equiv (Fin p) ℝ).symm
        (P⁻¹.mulVec (k • (a_hat t - a_bar t)).ofLp) =
        k • (EuclideanSpace.equiv (Fin p) ℝ).symm (P⁻¹.mulVec (a_hat t - a_bar t).ofLp) := by
      ext i
      change (P⁻¹ *ᵥ (k • (a_hat t - a_bar t).ofLp)) i = k * (P⁻¹ *ᵥ (a_hat t - a_bar t).ofLp) i
      rw [Matrix.mulVec_smul]; simp
    rw [real_inner_comm (a_hat t - a) (Y (x t) t), hlin, hlin2, inner_sub_right, inner_smul_right,
      inner_smul_right, inner_smul_right]
    have hsub : (a_bar t - a) - (a_hat t - a) = -(a_hat t - a_bar t) := by abel
    have h0 : ⟪a_bar t - a, (EuclideanSpace.equiv (Fin p) ℝ).symm
          (P⁻¹.mulVec (a_hat t - a_bar t).ofLp)⟫ -
        ⟪a_hat t - a, (EuclideanSpace.equiv (Fin p) ℝ).symm
          (P⁻¹.mulVec (a_hat t - a_bar t).ofLp)⟫ =
        -quadForm P⁻¹ (a_hat t - a_bar t) := by
      rw [← inner_sub_left, hsub, inner_neg_left, ← quadForm_def]
    dsimp only [g]; linear_combination k * h0
  have hs_cont : ContinuousOn s (Ici (0 : ℝ)) := fun t ht ↦
    (hs_deriv t ht).continuousAt.continuousWithinAt
  have ha_cont : ContinuousOn a_hat (Ici (0 : ℝ)) := fun t ht ↦
    (ha_deriv t ht).continuousAt.continuousWithinAt
  have habar_cont : ContinuousOn a_bar (Ici (0 : ℝ)) := fun t ht ↦
    (habar_deriv t ht).continuousAt.continuousWithinAt
  have hq_cont : ContinuousOn (fun t ↦ quadForm P⁻¹ (a_hat t - a_bar t)) (Ici (0 : ℝ)) :=
    continuousOn_quadForm P⁻¹ (ha_cont.sub habar_cont)
  have hg_cont : ContinuousOn g (Ici (0 : ℝ)) :=
    (continuousOn_const.mul (hs_cont.pow 2)).add (continuousOn_const.mul hq_cont)
  obtain ⟨hV_le, hg_int, _⟩ := lyapunov_nonneg_antitone_and_integrableOn hV_nn hV_deriv
    hg_cont.neg hg_cont
    (fun t _ ↦ add_nonneg (by positivity)
      (mul_nonneg hk.le (quadForm_nonneg hPinv_pd.posSemidef _)))
    (fun _ _ ↦ le_rfl)
  have hs_L2 : IntegrableOn (fun t ↦ s t ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul hη (hs_cont.pow 2) (fun _ _ ↦ sq_nonneg _)
      (fun t _ ↦ by
        dsimp [g]
        linarith [mul_nonneg hk.le (quadForm_nonneg hPinv_pd.posSemidef (a_hat t - a_bar t))])
      hg_int
  have hdiff_L2 : IntegrableOn (fun t ↦ ‖a_hat t - a_bar t‖ ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul (mul_pos hk hcP_pos) ((ha_cont.sub habar_cont).norm.pow 2)
      (fun _ _ ↦ sq_nonneg _) (fun t _ ↦ by
        have hq := hcP (a_hat t - a_bar t)
        dsimp [g]; nlinarith [show 0 ≤ η * s t ^ 2 by positivity]) hg_int
  set B : ℝ := max (Real.sqrt (2 * V 0)) (Real.sqrt (2 * V 0 / cP))
  have hB_nn : 0 ≤ B := le_max_of_le_left (Real.sqrt_nonneg _)
  have hbd : ∀ t ≥ (0 : ℝ), |s t| ≤ B ∧ ‖a_hat t - a‖ ≤ B ∧ ‖a_bar t - a‖ ≤ B := fun t ht ↦ by
    have hVt := hV_le t ht
    have hq1 := quadForm_nonneg hPinv_pd.posSemidef (a_hat t - a)
    have hq2 := quadForm_nonneg hPinv_pd.posSemidef (a_bar t - a)
    have hs2 : s t ^ 2 ≤ 2 * V 0 := by dsimp only [V] at hVt ⊢; linarith
    have ha2 : ‖a_hat t - a‖ ^ 2 ≤ 2 * V 0 / cP := by
      have := hcP (a_hat t - a); rw [le_div_iff₀ hcP_pos]; dsimp only [V] at hVt ⊢
      nlinarith [show 0 ≤ (1 / 2 : ℝ) * s t ^ 2 by positivity]
    have hb2 : ‖a_bar t - a‖ ^ 2 ≤ 2 * V 0 / cP := by
      have := hcP (a_bar t - a); rw [le_div_iff₀ hcP_pos]; dsimp only [V] at hVt ⊢
      nlinarith [show 0 ≤ (1 / 2 : ℝ) * s t ^ 2 by positivity]
    refine ⟨?_, norm_le_of_sq_le _ ha2 (le_max_right _ _),
      norm_le_of_sq_le _ hb2 (le_max_right _ _)⟩
    rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt hs2).trans (le_max_left _ _)
  have hB_d : 0 ≤ B_d := (norm_nonneg (x_d 0)).trans (hx_d 0 le_rfl)
  obtain ⟨hx_bd, _, hf_bd, hs_lim, hx_lim⟩ :=
    linearSliding_bootstrap hη hsys hB_d hx_d hY_loc hB_nn (fun t ht ↦ (hbd t ht).1)
      hB_nn (fun t ht ↦ (hbd t ht).2.1) hs_deriv hs_L2
  exact ⟨⟨B, hB_nn, hbd⟩, hx_bd, hf_bd, hs_L2, hdiff_L2, hs_lim, hx_lim⟩

/-- **First-order elastic Tyukin adaptation law**:
under `IsTyukinMonotone f α a D₁` and `IsLocallyBoundedUniformlyInTime f`, consider an
`(m + 1)`-st order sliding system `(x, x_d, s)` with bounded desired trajectory `x_d`, sliding
dynamics `s' = -η s + f̃`, and elastic adaptation law
`a_hat' = -f̃ • P α(x, t) + k (a_bar - a_hat)`, `a_bar' = k (a_hat - a_bar)` with `η, k > 0` and
symmetric positive-definite `P`.
The Lyapunov function `V = (1/2) (quadForm P⁻¹ (a_hat - a) + quadForm P⁻¹ (a_bar - a))` satisfies
`V' ≤ -(1 / D₁) f̃^2 - k * quadForm P⁻¹ (a_hat - a_bar)`.
Hence `(s, a_hat, a_bar, x)` remain bounded, `f̃ ∈ L^∞ ∩ L²`, `a_hat - a_bar ∈ L²`,
`s ∈ L^∞ ∩ L²`, `s(t) → 0`, and `x(t) - x_d(t) → 0`. -/
theorem elastic_tyukin_convergence
    {f : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {α : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → EuclideanSpace ℝ (Fin p)}
    {x x_d : ℝ → EuclideanSpace ℝ (Fin (m + 1))}
    {s : ℝ → ℝ}
    {a_hat a_bar : ℝ → EuclideanSpace ℝ (Fin p)}
    {P : Matrix (Fin p) (Fin p) ℝ}
    {a : EuclideanSpace ℝ (Fin p)} {lam D₁ η k B_d : ℝ}
    (hT : IsTyukinMonotone f α a D₁)
    (hη : 0 < η) (hk : 0 < k)
    (hP : P.PosDef)
    (hsys : IsSlidingSystem lam x x_d s)
    (hx_d : ∀ t ≥ (0 : ℝ), ‖x_d t‖ ≤ B_d)
    (hf_loc : IsLocallyBoundedUniformlyInTime f)
    (hs_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt s (-η * s t + (f (x t) (a_hat t) t - f (x t) a t)) t)
    (ha_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt a_hat
      (-((f (x t) (a_hat t) t - f (x t) a t) • Matrix.toEuclideanLin P (α (x t) t)) +
        k • (a_bar t - a_hat t)) t)
    (habar_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt a_bar (k • (a_hat t - a_bar t)) t)
    (hf_cont : ContinuousOn (fun t ↦ f (x t) (a_hat t) t - f (x t) a t) (Ici (0 : ℝ)))
    (hα_cont : ContinuousOn (fun t ↦ α (x t) t) (Ici (0 : ℝ))) :
    (∃ B ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |s t| ≤ B ∧ ‖a_hat t - a‖ ≤ B ∧ ‖a_bar t - a‖ ≤ B) ∧
    (∃ B_x ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ B_x) ∧
    (∃ B_f ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |f (x t) (a_hat t) t - f (x t) a t| ≤ B_f) ∧
    IntegrableOn (fun t ↦ (f (x t) (a_hat t) t - f (x t) a t) ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ ‖a_hat t - a_bar t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ s t ^ 2) (Ici (0 : ℝ)) volume ∧
    Tendsto s atTop (𝓝 0) ∧
    Tendsto (fun t ↦ x t - x_d t) atTop (𝓝 0) := by
  have hD₁ : 0 < D₁ := hT.1
  have hPinv_pd : P⁻¹.PosDef := hP.inv
  have hPinv_P : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP.det_pos.ne')
  have hPinv_sym : (P⁻¹)ᵀ = P⁻¹ := by simpa [Matrix.IsHermitian] using hPinv_pd.isHermitian
  obtain ⟨cP, hcP_pos, hcP⟩ := exists_pos_mul_norm_sq_le_quadForm hPinv_pd
  set f_tilde : ℝ → ℝ := fun t ↦ f (x t) (a_hat t) t - f (x t) a t
  set V : ℝ → ℝ := fun τ ↦
    (1 / 2 : ℝ) * quadForm P⁻¹ (a_hat τ - a) + (1 / 2 : ℝ) * quadForm P⁻¹ (a_bar τ - a)
  set V' : ℝ → ℝ := fun t ↦
    -⟪a_hat t - a, α (x t) t⟫ * f_tilde t - k * quadForm P⁻¹ (a_hat t - a_bar t)
  set g : ℝ → ℝ := fun t ↦
    (1 / D₁) * f_tilde t ^ 2 + k * quadForm P⁻¹ (a_hat t - a_bar t)
  have hV_nn : ∀ t ≥ (0 : ℝ), 0 ≤ V t := fun t _ ↦
    add_nonneg (mul_nonneg (by norm_num) (quadForm_nonneg hPinv_pd.posSemidef _))
      (mul_nonneg (by norm_num) (quadForm_nonneg hPinv_pd.posSemidef _))
  have hV_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt V (V' t) t := fun t ht ↦ by
    have h2 := hasDerivAt_half_quadForm hPinv_sym ((ha_deriv t ht).sub_const a)
    have h3 := hasDerivAt_half_quadForm hPinv_sym ((habar_deriv t ht).sub_const a)
    refine (h2.fun_add h3).congr_deriv ?_
    have hlin : (EuclideanSpace.equiv (Fin p) ℝ).symm
        (P⁻¹.mulVec (-(f_tilde t • Matrix.toEuclideanLin P (α (x t) t)) +
          k • (a_bar t - a_hat t)).ofLp) =
        (-f_tilde t) • α (x t) t - k • (EuclideanSpace.equiv (Fin p) ℝ).symm
          (P⁻¹.mulVec (a_hat t - a_bar t).ofLp) := by
      ext i
      change (P⁻¹ *ᵥ (-(f_tilde t • (P *ᵥ (α (x t) t).ofLp)) + k • (a_bar t - a_hat t).ofLp)) i =
        (-f_tilde t) * (α (x t) t).ofLp i - k * (P⁻¹ *ᵥ (a_hat t - a_bar t).ofLp) i
      have hba : (a_bar t - a_hat t).ofLp = -(a_hat t - a_bar t).ofLp := by
        ext j; simp [Pi.sub_apply]
      rw [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, hPinv_P, Matrix.one_mulVec, hba, Matrix.mulVec_neg]
      simp [Pi.add_apply, Pi.neg_apply, Pi.smul_apply]; ring
    have hlin2 : (EuclideanSpace.equiv (Fin p) ℝ).symm
        (P⁻¹.mulVec (k • (a_hat t - a_bar t)).ofLp) =
        k • (EuclideanSpace.equiv (Fin p) ℝ).symm (P⁻¹.mulVec (a_hat t - a_bar t).ofLp) := by
      ext i
      change (P⁻¹ *ᵥ (k • (a_hat t - a_bar t).ofLp)) i = k * (P⁻¹ *ᵥ (a_hat t - a_bar t).ofLp) i
      rw [Matrix.mulVec_smul]; simp
    rw [hlin, hlin2, inner_sub_right, inner_smul_right, inner_smul_right, inner_smul_right]
    have hsub : (a_bar t - a) - (a_hat t - a) = -(a_hat t - a_bar t) := by abel
    have h1 : ⟪a_bar t - a, (EuclideanSpace.equiv (Fin p) ℝ).symm
          (P⁻¹.mulVec (a_hat t - a_bar t).ofLp)⟫ -
        ⟪a_hat t - a, (EuclideanSpace.equiv (Fin p) ℝ).symm
          (P⁻¹.mulVec (a_hat t - a_bar t).ofLp)⟫ =
        -quadForm P⁻¹ (a_hat t - a_bar t) := by
      rw [← inner_sub_left, hsub, inner_neg_left, ← quadForm_def]
    dsimp only [V']; linear_combination k * h1
  have ha_cont : ContinuousOn a_hat (Ici (0 : ℝ)) := fun t ht ↦
    (ha_deriv t ht).continuousAt.continuousWithinAt
  have habar_cont : ContinuousOn a_bar (Ici (0 : ℝ)) := fun t ht ↦
    (habar_deriv t ht).continuousAt.continuousWithinAt
  have hq_cont : ContinuousOn (fun t ↦ quadForm P⁻¹ (a_hat t - a_bar t)) (Ici (0 : ℝ)) :=
    continuousOn_quadForm P⁻¹ (ha_cont.sub habar_cont)
  have hV'_cont : ContinuousOn V' (Ici (0 : ℝ)) :=
    (((ha_cont.sub (continuousOn_const (c := a))).inner hα_cont).neg.mul hf_cont).sub
      (continuousOn_const.mul hq_cont)
  have hg_cont : ContinuousOn g (Ici (0 : ℝ)) :=
    (continuousOn_const.mul (hf_cont.pow 2)).add (continuousOn_const.mul hq_cont)
  have hdec : ∀ t ≥ (0 : ℝ), V' t ≤ -g t := fun t _ ↦ by
    have htyuk := hT.sq_div_le_mul_inner (x t) (a_hat t) t
    dsimp [V', g, f_tilde] at htyuk ⊢
    linarith
  obtain ⟨hV_le, hg_int, _⟩ := lyapunov_nonneg_antitone_and_integrableOn hV_nn hV_deriv
    hV'_cont hg_cont
    (fun t _ ↦ add_nonneg (by positivity)
      (mul_nonneg hk.le (quadForm_nonneg hPinv_pd.posSemidef _))) hdec
  have hf_L2 : IntegrableOn (fun t ↦ f_tilde t ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul (one_div_pos.mpr hD₁) (hf_cont.pow 2) (fun _ _ ↦ sq_nonneg _)
      (fun t _ ↦ by
        dsimp [g]
        linarith [mul_nonneg hk.le (quadForm_nonneg hPinv_pd.posSemidef (a_hat t - a_bar t))])
      hg_int
  have hdiff_L2 : IntegrableOn (fun t ↦ ‖a_hat t - a_bar t‖ ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul (mul_pos hk hcP_pos) ((ha_cont.sub habar_cont).norm.pow 2)
      (fun _ _ ↦ sq_nonneg _) (fun t _ ↦ by
        have hq := hcP (a_hat t - a_bar t)
        dsimp [g]; nlinarith [show 0 ≤ (1 / D₁) * f_tilde t ^ 2 by positivity]) hg_int
  set B_p : ℝ := Real.sqrt (2 * V 0 / cP)
  have hp_bd : ∀ t ≥ (0 : ℝ), ‖a_hat t - a‖ ≤ B_p ∧ ‖a_bar t - a‖ ≤ B_p := fun t ht ↦ by
    have hVt := hV_le t ht
    have hq1 := quadForm_nonneg hPinv_pd.posSemidef (a_hat t - a)
    have hq2 := quadForm_nonneg hPinv_pd.posSemidef (a_bar t - a)
    have ha2 : ‖a_hat t - a‖ ^ 2 ≤ 2 * V 0 / cP := by
      have := hcP (a_hat t - a); rw [le_div_iff₀ hcP_pos]; dsimp only [V] at hVt ⊢; nlinarith
    have hb2 : ‖a_bar t - a‖ ^ 2 ≤ 2 * V 0 / cP := by
      have := hcP (a_bar t - a); rw [le_div_iff₀ hcP_pos]; dsimp only [V] at hVt ⊢; nlinarith
    exact ⟨norm_le_of_sq_le _ ha2 le_rfl, norm_le_of_sq_le _ hb2 le_rfl⟩
  have hB_d : 0 ≤ B_d := (norm_nonneg (x_d 0)).trans (hx_d 0 le_rfl)
  obtain ⟨⟨B_s, hB_s_nn, hs_bd⟩, hx_bd, hf_bd, hs_L2, hs_lim, hx_lim⟩ :=
    errorModel_convergence_of_integrableOn hη hsys hB_d hx_d
      (fun t ht ↦ (hp_bd t ht).1) hf_loc hs_deriv hf_cont hf_L2
  set B : ℝ := max B_s B_p
  have hB_nn : 0 ≤ B := le_max_of_le_left hB_s_nn
  refine ⟨⟨B, hB_nn, fun t ht ↦ ⟨(hs_bd t ht).trans (le_max_left _ _),
    ((hp_bd t ht).1).trans (le_max_right _ _),
    ((hp_bd t ht).2).trans (le_max_right _ _)⟩⟩,
    hx_bd, hf_bd, hf_L2, hdiff_L2, hs_L2, hs_lim, hx_lim⟩

end FirstOrderElastic

/-! ### 2. Higher-Order Elastic Adaptation Laws -/

section HigherOrderElastic

variable {m p : ℕ}

/-- **Higher-order Tyukin momentum law with elastic coupling in `a_hat`**:
under `IsTyukinMonotone f α a D₁` and `IsLocallyBoundedUniformlyInTime f`, consider an
`(m + 1)`-st order sliding system `(x, x_d, s)` with bounded desired trajectory `x_d`, sliding
dynamics `s' = -η s + f̃`, and higher-order elastic law `v_hat' = -γ f̃ α(x, t)`,
`a_hat' = β N (v_hat - a_hat) + k β N (a_bar - a_hat)`, `a_bar' = k β N (a_hat - a_bar)` with
`N = 1 + μ ‖α(x, t)‖^2`, `1/3 ≤ k < 1`, and `μ > 2 D₁ γ / (β (1 - k))`.
Then `(s, v_hat, a_hat, a_bar, x)` remain bounded, `f̃ ∈ L^∞ ∩ L²`, `a_hat - v_hat ∈ L²`,
`a_hat - a_bar ∈ L²`, `s ∈ L^∞ ∩ L²`, `s(t) → 0`, and `x(t) - x_d(t) → 0`. -/
theorem elastic_higherOrder_a_convergence
    {f : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {α : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → EuclideanSpace ℝ (Fin p)}
    {x x_d : ℝ → EuclideanSpace ℝ (Fin (m + 1))}
    {s : ℝ → ℝ}
    {a_hat a_bar v_hat : ℝ → EuclideanSpace ℝ (Fin p)}
    {a : EuclideanSpace ℝ (Fin p)} {lam D₁ η γ β k μ B_d : ℝ}
    (hT : IsTyukinMonotone f α a D₁)
    (hη : 0 < η) (hγ : 0 < γ) (hβ : 0 < β)
    (hk_lo : (1 / 3 : ℝ) ≤ k) (hk_hi : k < 1)
    (hμ : 2 * D₁ * γ / (β * (1 - k)) < μ)
    (hsys : IsSlidingSystem lam x x_d s)
    (hx_d : ∀ t ≥ (0 : ℝ), ‖x_d t‖ ≤ B_d)
    (hf_loc : IsLocallyBoundedUniformlyInTime f)
    (hs_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt s (-η * s t + (f (x t) (a_hat t) t - f (x t) a t)) t)
    (hv_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt v_hat (-(γ * (f (x t) (a_hat t) t - f (x t) a t)) • α (x t) t) t)
    (ha_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt a_hat ((β * (1 + μ * ‖α (x t) t‖ ^ 2)) • (v_hat t - a_hat t) +
        (k * β * (1 + μ * ‖α (x t) t‖ ^ 2)) • (a_bar t - a_hat t)) t)
    (habar_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt a_bar ((k * β * (1 + μ * ‖α (x t) t‖ ^ 2)) • (a_hat t - a_bar t)) t)
    (hf_cont : ContinuousOn (fun t ↦ f (x t) (a_hat t) t - f (x t) a t) (Ici (0 : ℝ)))
    (hα_cont : ContinuousOn (fun t ↦ α (x t) t) (Ici (0 : ℝ))) :
    (∃ B ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ),
      |s t| ≤ B ∧ ‖v_hat t - a‖ ≤ B ∧ ‖a_hat t - a‖ ≤ B ∧ ‖a_bar t - a‖ ≤ B ∧
      ‖a_hat t - v_hat t‖ ≤ B ∧ ‖a_bar t - a_hat t‖ ≤ B) ∧
    (∃ B_x ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ B_x) ∧
    (∃ B_f ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |f (x t) (a_hat t) t - f (x t) a t| ≤ B_f) ∧
    IntegrableOn (fun t ↦ (f (x t) (a_hat t) t - f (x t) a t) ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ ‖a_hat t - v_hat t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ ‖a_hat t - a_bar t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ s t ^ 2) (Ici (0 : ℝ)) volume ∧
    Tendsto s atTop (𝓝 0) ∧
    Tendsto (fun t ↦ x t - x_d t) atTop (𝓝 0) := by
  have hD₁ : 0 < D₁ := hT.1
  have hk_pos : 0 < k := by linarith
  have hμ' : 2 * γ * D₁ / (β * (1 - k)) < μ := by
    convert hμ using 2; ring
  obtain ⟨δ, c_u, c_v, ε, hδ_pos, hcu_pos, hcv_pos, hε_pos, h1mε_pos, _, hμ_pos,
      hcu_eq, hcv_eq, hprod⟩ :=
    elastic_av_params (ρ := 0) hD₁ hγ hβ hk_lo hk_hi (mul_pos hβ (sub_pos.mpr hk_hi)) hμ'
  set f_tilde : ℝ → ℝ := fun t ↦ f (x t) (a_hat t) t - f (x t) a t
  set N : ℝ → ℝ := fun t ↦ 1 + μ * ‖α (x t) t‖ ^ 2
  set V : ℝ → ℝ := fun τ ↦
    (1 / (2 * γ)) * (‖v_hat τ - a‖ ^ 2 + ‖a_hat τ - v_hat τ‖ ^ 2 +
      (1 + δ) * ‖a_bar τ - a_hat τ‖ ^ 2)
  set V' : ℝ → ℝ := fun t ↦
    -⟪a_hat t - a, α (x t) t⟫ * f_tilde t - (β * N t / γ) * ‖a_hat t - v_hat t‖ ^ 2 +
      (k * β * N t / γ) * ⟪a_hat t - v_hat t, a_bar t - a_hat t⟫ +
      2 * f_tilde t * ⟪a_hat t - v_hat t, α (x t) t⟫ -
      ((1 + δ) * 2 * k * β * N t / γ) * ‖a_hat t - a_bar t‖ ^ 2 +
      ((1 + δ) * β * N t / γ) * ⟪a_hat t - a_bar t, v_hat t - a_hat t⟫
  set g : ℝ → ℝ := fun t ↦
    (ε / D₁) * f_tilde t ^ 2 + (β * c_u / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2 +
      (β * c_v / (2 * γ)) * ‖a_hat t - a_bar t‖ ^ 2
  have hV_nn : ∀ t ≥ (0 : ℝ), 0 ≤ V t := fun t _ ↦ by dsimp [V]; positivity
  have hV_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt V (V' t) t := fun t ht ↦ by
    have h1 := hasDerivAt_norm_sq (w := fun τ ↦ v_hat τ - a)
      ((hv_deriv t ht).fun_sub (hasDerivAt_const t a))
    have h2 := hasDerivAt_norm_sq (w := fun τ ↦ a_hat τ - v_hat τ)
      ((ha_deriv t ht).fun_sub (hv_deriv t ht))
    have h3 := (hasDerivAt_norm_sq (w := fun τ ↦ a_bar τ - a_hat τ)
      ((habar_deriv t ht).fun_sub (ha_deriv t ht))).const_mul (1 + δ)
    refine (((h1.fun_add h2).fun_add h3).const_mul (1 / (2 * γ))).congr_deriv ?_
    dsimp only [V']
    set ea := a_hat t - a
    set uv := a_hat t - v_hat t
    set ab := a_hat t - a_bar t
    have hv_a : v_hat t - a = ea - uv := by dsimp [ea, uv]; abel
    have hneg_uv : v_hat t - a_hat t = -uv := by dsimp [uv]; abel
    have hneg_ab : a_bar t - a_hat t = -ab := by dsimp [ab]; abel
    rw [sub_zero, hv_a, hneg_uv, hneg_ab]
    simp only [inner_sub_left, inner_neg_left, inner_add_right, inner_sub_right,
      inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm uv ab]
    dsimp [N, f_tilde]; field_simp [hγ.ne']; ring
  have ha_cont : ContinuousOn a_hat (Ici (0 : ℝ)) := fun t ht ↦
    (ha_deriv t ht).continuousAt.continuousWithinAt
  have habar_cont : ContinuousOn a_bar (Ici (0 : ℝ)) := fun t ht ↦
    (habar_deriv t ht).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v_hat (Ici (0 : ℝ)) := fun t ht ↦
    (hv_deriv t ht).continuousAt.continuousWithinAt
  have hN_cont : ContinuousOn N (Ici (0 : ℝ)) :=
    continuousOn_const.add (continuousOn_const.mul (hα_cont.norm.pow 2))
  have hV'_cont : ContinuousOn V' (Ici (0 : ℝ)) :=
    (((((((ha_cont.sub (continuousOn_const (c := a))).inner hα_cont).neg.mul hf_cont).sub
      (((continuousOn_const.mul hN_cont).div_const γ).mul
        ((ha_cont.sub hv_cont).norm.pow 2))).add
      (((continuousOn_const.mul hN_cont).div_const γ).mul
        ((ha_cont.sub hv_cont).inner (habar_cont.sub ha_cont)))).add
      ((continuousOn_const.mul hf_cont).mul ((ha_cont.sub hv_cont).inner hα_cont))).sub
      (((continuousOn_const.mul hN_cont).div_const γ).mul
        ((ha_cont.sub habar_cont).norm.pow 2))).add
      (((continuousOn_const.mul hN_cont).div_const γ).mul
        ((ha_cont.sub habar_cont).inner (hv_cont.sub ha_cont)))
  have hg_cont : ContinuousOn g (Ici (0 : ℝ)) :=
    ((continuousOn_const.mul (hf_cont.pow 2)).add
      (continuousOn_const.mul ((ha_cont.sub hv_cont).norm.pow 2))).add
      (continuousOn_const.mul ((ha_cont.sub habar_cont).norm.pow 2))
  have hdec : ∀ t ≥ (0 : ℝ), V' t ≤ -g t := fun t _ ↦ by
    have hf_part := elastic_f_part_le (a_hat t - a) (a_hat t - v_hat t) (α (x t) t)
      (ft := f_tilde t) hD₁ h1mε_pos (hT.sq_div_le_mul_inner (x t) (a_hat t) t) hprod
    have huv_part := elastic_uv_part_le (a_hat t) (a_bar t) (v_hat t) (α (x t) t)
      hβ hγ hk_pos hδ_pos hμ_pos.le hcv_pos hcu_eq hcv_eq
      (rfl : N t = 1 + μ * ‖α (x t) t‖ ^ 2)
    dsimp only [V', g]; linarith [hf_part, huv_part]
  obtain ⟨hV_le, hg_int, _⟩ := lyapunov_nonneg_antitone_and_integrableOn hV_nn hV_deriv
    hV'_cont hg_cont (fun t _ ↦ by dsimp [g]; positivity) hdec
  have hf_L2 : IntegrableOn (fun t ↦ f_tilde t ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul (div_pos hε_pos hD₁) (hf_cont.pow 2) (fun _ _ ↦ sq_nonneg _)
      (fun t _ ↦ by dsimp [g]; linarith [show 0 ≤ (β * c_u / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2 +
        (β * c_v / (2 * γ)) * ‖a_hat t - a_bar t‖ ^ 2 by positivity]) hg_int
  have hav_L2 : IntegrableOn (fun t ↦ ‖a_hat t - v_hat t‖ ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul (by positivity : 0 < β * c_u / (2 * γ))
      ((ha_cont.sub hv_cont).norm.pow 2) (fun _ _ ↦ sq_nonneg _)
      (fun t _ ↦ by dsimp [g]; linarith [show 0 ≤ (ε / D₁) * f_tilde t ^ 2 +
        (β * c_v / (2 * γ)) * ‖a_hat t - a_bar t‖ ^ 2 by positivity]) hg_int
  have hab_L2 : IntegrableOn (fun t ↦ ‖a_hat t - a_bar t‖ ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul (by positivity : 0 < β * c_v / (2 * γ))
      ((ha_cont.sub habar_cont).norm.pow 2) (fun _ _ ↦ sq_nonneg _)
      (fun t _ ↦ by dsimp [g]; linarith [show 0 ≤ (ε / D₁) * f_tilde t ^ 2 +
        (β * c_u / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2 by positivity]) hg_int
  set B_p : ℝ := Real.sqrt (2 * γ * V 0)
  have hp_bd : ∀ t ≥ (0 : ℝ),
      ‖v_hat t - a‖ ≤ B_p ∧ ‖a_hat t - v_hat t‖ ≤ B_p ∧ ‖a_bar t - a_hat t‖ ≤ B_p ∧
      ‖a_hat t - a‖ ≤ 2 * B_p ∧ ‖a_bar t - a‖ ≤ 3 * B_p := fun t ht ↦ by
    have hsb := elastic_sublevel_bounds (V₀ := V 0) (v_hat t) a (a_hat t) (a_bar t) a hγ
      hδ_pos.le rfl (by simpa [V] using hV_le t ht)
    exact ⟨hsb.1, hsb.2.2.1, hsb.2.2.2.2.1, hsb.2.2.2.2.2.1, hsb.2.2.2.2.2.2⟩
  have hB_d : 0 ≤ B_d := (norm_nonneg (x_d 0)).trans (hx_d 0 le_rfl)
  obtain ⟨⟨B_s, hB_s_nn, hs_bd⟩, hx_bd, hf_bd, hs_L2, hs_lim, hx_lim⟩ :=
    errorModel_convergence_of_integrableOn hη hsys hB_d hx_d
      (fun t ht ↦ (hp_bd t ht).2.2.2.1) hf_loc hs_deriv hf_cont hf_L2
  set B : ℝ := max B_s (3 * B_p)
  have hB_nn : 0 ≤ B := le_max_of_le_left hB_s_nn
  have hB_p_nn : 0 ≤ B_p := Real.sqrt_nonneg _
  refine ⟨⟨B, hB_nn, fun t ht ↦ ?_⟩, hx_bd, hf_bd, hf_L2, hav_L2, hab_L2, hs_L2, hs_lim, hx_lim⟩
  rcases hp_bd t ht with ⟨hv_le, hav_le, hab_le, ha_le, habar_le⟩
  exact ⟨(hs_bd t ht).trans (le_max_left _ _),
    (hv_le.trans (by linarith)).trans (le_max_right _ _),
    (ha_le.trans (by linarith)).trans (le_max_right _ _),
    habar_le.trans (le_max_right _ _),
    (hav_le.trans (by linarith)).trans (le_max_right _ _),
    (hab_le.trans (by linarith)).trans (le_max_right _ _)⟩

/-- **Higher-order Tyukin momentum law with elastic coupling in `v_hat`**:
under `IsTyukinMonotone f α a D₁` and `IsLocallyBoundedUniformlyInTime f`, consider an
`(m + 1)`-st order sliding system `(x, x_d, s)` with bounded desired trajectory `x_d`, sliding
dynamics `s' = -η s + f̃`, and higher-order elastic law
`v_hat' = -γ f̃ α(x, t) + ρ (v_bar - v_hat)`, `v_bar' = ρ (v_hat - v_bar)`,
`a_hat' = β N (v_hat - a_hat)` with `N = 1 + μ ‖α(x, t)‖^2`, `0 < ρ < 2 β`, and `μ > γ D₁ / β`.
The Lyapunov function `V = (1/(2 γ)) (‖v_hat - a‖^2 + ‖v_bar - a‖^2 + ‖a_hat - v_hat‖^2)` yields
bounded `(s, v_hat, v_bar, a_hat, x)`, `f̃ ∈ L^∞ ∩ L²`, `v_hat - v_bar ∈ L²`,
`v_hat - a_hat ∈ L²`, `s ∈ L^∞ ∩ L²`, `s(t) → 0`, and `x(t) - x_d(t) → 0`. -/
theorem elastic_higherOrder_v_convergence
    {f : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {α : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → EuclideanSpace ℝ (Fin p)}
    {x x_d : ℝ → EuclideanSpace ℝ (Fin (m + 1))}
    {s : ℝ → ℝ}
    {a_hat v_hat v_bar : ℝ → EuclideanSpace ℝ (Fin p)}
    {a : EuclideanSpace ℝ (Fin p)} {lam D₁ η γ β ρ μ B_d : ℝ}
    (hT : IsTyukinMonotone f α a D₁)
    (hη : 0 < η) (hγ : 0 < γ) (hβ : 0 < β) (hρ_pos : 0 < ρ)
    (hρ_hi : ρ < 2 * β)
    (hμ : γ * D₁ / β < μ)
    (hsys : IsSlidingSystem lam x x_d s)
    (hx_d : ∀ t ≥ (0 : ℝ), ‖x_d t‖ ≤ B_d)
    (hf_loc : IsLocallyBoundedUniformlyInTime f)
    (hs_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt s (-η * s t + (f (x t) (a_hat t) t - f (x t) a t)) t)
    (hv_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt v_hat (-(γ * (f (x t) (a_hat t) t - f (x t) a t)) • α (x t) t +
        ρ • (v_bar t - v_hat t)) t)
    (hvbar_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt v_bar (ρ • (v_hat t - v_bar t)) t)
    (ha_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt a_hat ((β * (1 + μ * ‖α (x t) t‖ ^ 2)) • (v_hat t - a_hat t)) t)
    (hf_cont : ContinuousOn (fun t ↦ f (x t) (a_hat t) t - f (x t) a t) (Ici (0 : ℝ)))
    (hα_cont : ContinuousOn (fun t ↦ α (x t) t) (Ici (0 : ℝ))) :
    (∃ B ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ),
      |s t| ≤ B ∧ ‖v_hat t - a‖ ≤ B ∧ ‖v_bar t - a‖ ≤ B ∧
      ‖a_hat t - a‖ ≤ B ∧ ‖v_hat t - a_hat t‖ ≤ B) ∧
    (∃ B_x ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ B_x) ∧
    (∃ B_f ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |f (x t) (a_hat t) t - f (x t) a t| ≤ B_f) ∧
    IntegrableOn (fun t ↦ (f (x t) (a_hat t) t - f (x t) a t) ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ ‖v_hat t - v_bar t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ ‖v_hat t - a_hat t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ s t ^ 2) (Ici (0 : ℝ)) volume ∧
    Tendsto s atTop (𝓝 0) ∧
    Tendsto (fun t ↦ x t - x_d t) atTop (𝓝 0) := by
  have hD₁ : 0 < D₁ := hT.1
  have h2βmρ : 0 < 2 * β - ρ := sub_pos.mpr hρ_hi
  have hμ_pos : 0 < μ := (div_pos (mul_pos hγ hD₁) hβ).trans hμ
  set ε : ℝ := 1 - γ * D₁ / (β * μ)
  have hε_pos : 0 < ε := by
    dsimp [ε]
    rw [sub_pos, div_lt_one (mul_pos hβ hμ_pos)]
    nlinarith [(div_lt_iff₀ hβ).mp hμ]
  have h1mε_eq : 1 - ε = γ * D₁ / (β * μ) := by dsimp [ε]; ring
  set f_tilde : ℝ → ℝ := fun t ↦ f (x t) (a_hat t) t - f (x t) a t
  set N : ℝ → ℝ := fun t ↦ 1 + μ * ‖α (x t) t‖ ^ 2
  set V : ℝ → ℝ := fun τ ↦
    (1 / (2 * γ)) * (‖v_hat τ - a‖ ^ 2 + ‖v_bar τ - a‖ ^ 2 + ‖a_hat τ - v_hat τ‖ ^ 2)
  set V' : ℝ → ℝ := fun t ↦
    -⟪a_hat t - a, α (x t) t⟫ * f_tilde t + 2 * f_tilde t * ⟪a_hat t - v_hat t, α (x t) t⟫ -
      (β * N t / γ) * ‖a_hat t - v_hat t‖ ^ 2 - (ρ / γ) * ‖v_hat t - v_bar t‖ ^ 2 -
      (ρ / γ) * ⟪a_hat t - v_hat t, v_bar t - v_hat t⟫
  set g : ℝ → ℝ := fun t ↦
    (ε / D₁) * f_tilde t ^ 2 + (ρ / (2 * γ)) * ‖v_hat t - v_bar t‖ ^ 2 +
      ((2 * β - ρ) / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2
  have hV_nn : ∀ t ≥ (0 : ℝ), 0 ≤ V t := fun t _ ↦ by dsimp [V]; positivity
  have hV_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt V (V' t) t := fun t ht ↦ by
    have h1 := hasDerivAt_norm_sq (w := fun τ ↦ v_hat τ - a)
      ((hv_deriv t ht).fun_sub (hasDerivAt_const t a))
    have h2 := hasDerivAt_norm_sq (w := fun τ ↦ v_bar τ - a)
      ((hvbar_deriv t ht).fun_sub (hasDerivAt_const t a))
    have h3 := hasDerivAt_norm_sq (w := fun τ ↦ a_hat τ - v_hat τ)
      ((ha_deriv t ht).fun_sub (hv_deriv t ht))
    refine (((h1.fun_add h2).fun_add h3).const_mul (1 / (2 * γ))).congr_deriv ?_
    dsimp only [V']
    set ea := a_hat t - a
    set uv := a_hat t - v_hat t
    set vb := v_hat t - v_bar t
    have hv_a : v_hat t - a = ea - uv := by dsimp [ea, uv]; abel
    have hvbar_a : v_bar t - a = (ea - uv) - vb := by dsimp [ea, uv, vb]; abel
    have hneg_uv : v_hat t - a_hat t = -uv := by dsimp [uv]; abel
    have hneg_vb : v_bar t - v_hat t = -vb := by dsimp [vb]; abel
    rw [sub_zero, sub_zero, hv_a, hvbar_a, hneg_uv, hneg_vb]
    simp only [inner_sub_left, inner_add_right, inner_sub_right,
      inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
    dsimp [N, f_tilde]; field_simp [hγ.ne']; ring
  have ha_cont : ContinuousOn a_hat (Ici (0 : ℝ)) := fun t ht ↦
    (ha_deriv t ht).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v_hat (Ici (0 : ℝ)) := fun t ht ↦
    (hv_deriv t ht).continuousAt.continuousWithinAt
  have hvbar_cont : ContinuousOn v_bar (Ici (0 : ℝ)) := fun t ht ↦
    (hvbar_deriv t ht).continuousAt.continuousWithinAt
  have hN_cont : ContinuousOn N (Ici (0 : ℝ)) :=
    continuousOn_const.add (continuousOn_const.mul (hα_cont.norm.pow 2))
  have hV'_cont : ContinuousOn V' (Ici (0 : ℝ)) :=
    ((((((ha_cont.sub (continuousOn_const (c := a))).inner hα_cont).neg.mul hf_cont).add
      ((continuousOn_const.mul hf_cont).mul ((ha_cont.sub hv_cont).inner hα_cont))).sub
      (((continuousOn_const.mul hN_cont).div_const γ).mul
        ((ha_cont.sub hv_cont).norm.pow 2))).sub
      (continuousOn_const.mul ((hv_cont.sub hvbar_cont).norm.pow 2))).sub
      (continuousOn_const.mul ((ha_cont.sub hv_cont).inner (hvbar_cont.sub hv_cont)))
  have hg_cont : ContinuousOn g (Ici (0 : ℝ)) :=
    ((continuousOn_const.mul (hf_cont.pow 2)).add
      (continuousOn_const.mul ((hv_cont.sub hvbar_cont).norm.pow 2))).add
      (continuousOn_const.mul ((ha_cont.sub hv_cont).norm.pow 2))
  have hdec : ∀ t ≥ (0 : ℝ), V' t ≤ -g t := fun t _ ↦ by
    have h1mε_pos : 0 < 1 - ε := by rw [h1mε_eq]; positivity
    have hf_part := elastic_f_part_le (a_hat t - a) (a_hat t - v_hat t) (α (x t) t)
      (ft := f_tilde t) (c₂ := β * μ / γ) hD₁ h1mε_pos
      (hT.sq_div_le_mul_inner (x t) (a_hat t) t) (by
        rw [h1mε_eq]; field_simp [hD₁.ne', hβ.ne', hμ_pos.ne', hγ.ne'])
    have hvw_part := elastic_vw_part_le (a_hat t) (v_hat t) (v_bar t) hρ_pos hγ
    have hN_split : (β * N t / γ) * ‖a_hat t - v_hat t‖ ^ 2 =
        (β / γ) * ‖a_hat t - v_hat t‖ ^ 2 +
          (β * μ / γ) * (‖a_hat t - v_hat t‖ * ‖α (x t) t‖) ^ 2 := by dsimp [N]; ring
    have hrhs_u : -(β / γ) * ‖a_hat t - v_hat t‖ ^ 2 + (ρ / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2 =
        -((2 * β - ρ) / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2 := by ring
    dsimp only [V', g]; linarith [hf_part, hvw_part, hN_split, hrhs_u]
  obtain ⟨hV_le, hg_int, _⟩ := lyapunov_nonneg_antitone_and_integrableOn hV_nn hV_deriv
    hV'_cont hg_cont (fun t _ ↦ by dsimp [g]; positivity) hdec
  have hf_L2 : IntegrableOn (fun t ↦ f_tilde t ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul (div_pos hε_pos hD₁) (hf_cont.pow 2) (fun _ _ ↦ sq_nonneg _)
      (fun t _ ↦ by dsimp [g]; linarith [show 0 ≤ (ρ / (2 * γ)) * ‖v_hat t - v_bar t‖ ^ 2 +
        ((2 * β - ρ) / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2 by positivity]) hg_int
  have hvb_L2 : IntegrableOn (fun t ↦ ‖v_hat t - v_bar t‖ ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul (by positivity : 0 < ρ / (2 * γ))
      ((hv_cont.sub hvbar_cont).norm.pow 2) (fun _ _ ↦ sq_nonneg _)
      (fun t _ ↦ by dsimp [g]; linarith [show 0 ≤ (ε / D₁) * f_tilde t ^ 2 +
        ((2 * β - ρ) / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2 by positivity]) hg_int
  have hav_L2 : IntegrableOn (fun t ↦ ‖v_hat t - a_hat t‖ ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul (f := fun t ↦ ‖v_hat t - a_hat t‖ ^ 2)
      (by positivity : 0 < (2 * β - ρ) / (2 * γ)) ((hv_cont.sub ha_cont).norm.pow 2)
      (fun _ _ ↦ sq_nonneg _) (fun t _ ↦ by
        rw [norm_sub_rev (v_hat t) (a_hat t)]
        dsimp [g]; linarith [show 0 ≤ (ε / D₁) * f_tilde t ^ 2 +
          (ρ / (2 * γ)) * ‖v_hat t - v_bar t‖ ^ 2 by positivity]) hg_int
  set B_p : ℝ := Real.sqrt (2 * γ * V 0)
  have hp_bd : ∀ t ≥ (0 : ℝ),
      ‖v_hat t - a‖ ≤ B_p ∧ ‖v_bar t - a‖ ≤ B_p ∧ ‖v_hat t - a_hat t‖ ≤ B_p ∧
      ‖a_hat t - a‖ ≤ 2 * B_p := fun t ht ↦ by
    have hsb := elastic_sublevel_bounds (V₀ := V 0) (v_hat t) (v_bar t) (a_hat t) (a_hat t) a hγ
      (le_refl (0 : ℝ)) rfl (by simpa [V] using hV_le t ht)
    exact ⟨hsb.1, hsb.2.1, hsb.2.2.2.1, hsb.2.2.2.2.2.1⟩
  have hB_d : 0 ≤ B_d := (norm_nonneg (x_d 0)).trans (hx_d 0 le_rfl)
  obtain ⟨⟨B_s, hB_s_nn, hs_bd⟩, hx_bd, hf_bd, hs_L2, hs_lim, hx_lim⟩ :=
    errorModel_convergence_of_integrableOn hη hsys hB_d hx_d
      (fun t ht ↦ (hp_bd t ht).2.2.2) hf_loc hs_deriv hf_cont hf_L2
  set B : ℝ := max B_s (2 * B_p)
  have hB_nn : 0 ≤ B := le_max_of_le_left hB_s_nn
  have hB_p_nn : 0 ≤ B_p := Real.sqrt_nonneg _
  refine ⟨⟨B, hB_nn, fun t ht ↦ ?_⟩, hx_bd, hf_bd, hf_L2, hvb_L2, hav_L2, hs_L2, hs_lim, hx_lim⟩
  rcases hp_bd t ht with ⟨hv_le, hvb_le, hav_le, ha_le⟩
  exact ⟨(hs_bd t ht).trans (le_max_left _ _),
    (hv_le.trans (by linarith)).trans (le_max_right _ _),
    (hvb_le.trans (by linarith)).trans (le_max_right _ _),
    ha_le.trans (le_max_right _ _),
    (hav_le.trans (by linarith)).trans (le_max_right _ _)⟩

/-- **Higher-order Tyukin momentum law with elastic coupling in both `a_hat` and `v_hat`**:
under `IsTyukinMonotone f α a D₁` and `IsLocallyBoundedUniformlyInTime f`, consider an
`(m + 1)`-st order sliding system `(x, x_d, s)` with bounded desired trajectory `x_d`, sliding
dynamics `s' = -η s + f̃`, and dual-elastic momentum law with `0 < ρ < β (1 - k)`, `1/3 ≤ k < 1`,
`N = 1 + μ ‖α(x, t)‖^2`, and `μ > 2 γ D₁ / (β (1 - k))`.
Then all trajectories `(s, v_hat, v_bar, a_hat, a_bar, x)` remain bounded, `f̃ ∈ L^∞ ∩ L²`,
`v_hat - v_bar ∈ L²`, `a_hat - a_bar ∈ L²`, `v_hat - a_hat ∈ L²`, `s ∈ L^∞ ∩ L²`, `s(t) → 0`,
and `x(t) - x_d(t) → 0`. -/
theorem elastic_higherOrder_av_convergence
    {f : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {α : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → EuclideanSpace ℝ (Fin p)}
    {x x_d : ℝ → EuclideanSpace ℝ (Fin (m + 1))}
    {s : ℝ → ℝ}
    {a_hat a_bar v_hat v_bar : ℝ → EuclideanSpace ℝ (Fin p)}
    {a : EuclideanSpace ℝ (Fin p)} {lam D₁ η γ β ρ k μ B_d : ℝ}
    (hT : IsTyukinMonotone f α a D₁)
    (hη : 0 < η) (hγ : 0 < γ) (hβ : 0 < β) (hρ_pos : 0 < ρ)
    (hk_lo : (1 / 3 : ℝ) ≤ k) (hk_hi : k < 1)
    (hρ_hi : ρ < β * (1 - k))
    (hμ : 2 * γ * D₁ / (β * (1 - k)) < μ)
    (hsys : IsSlidingSystem lam x x_d s)
    (hx_d : ∀ t ≥ (0 : ℝ), ‖x_d t‖ ≤ B_d)
    (hf_loc : IsLocallyBoundedUniformlyInTime f)
    (hs_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt s (-η * s t + (f (x t) (a_hat t) t - f (x t) a t)) t)
    (hv_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt v_hat (-(γ * (f (x t) (a_hat t) t - f (x t) a t)) • α (x t) t +
        ρ • (v_bar t - v_hat t)) t)
    (hvbar_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt v_bar (ρ • (v_hat t - v_bar t)) t)
    (ha_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt a_hat ((β * (1 + μ * ‖α (x t) t‖ ^ 2)) • (v_hat t - a_hat t) +
        (k * β * (1 + μ * ‖α (x t) t‖ ^ 2)) • (a_bar t - a_hat t)) t)
    (habar_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt a_bar ((k * β * (1 + μ * ‖α (x t) t‖ ^ 2)) • (a_hat t - a_bar t)) t)
    (hf_cont : ContinuousOn (fun t ↦ f (x t) (a_hat t) t - f (x t) a t) (Ici (0 : ℝ)))
    (hα_cont : ContinuousOn (fun t ↦ α (x t) t) (Ici (0 : ℝ))) :
    (∃ B ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ),
      |s t| ≤ B ∧ ‖v_hat t - a‖ ≤ B ∧ ‖v_bar t - a‖ ≤ B ∧
      ‖a_hat t - a‖ ≤ B ∧ ‖a_bar t - a‖ ≤ B ∧
      ‖v_hat t - a_hat t‖ ≤ B ∧ ‖a_bar t - a_hat t‖ ≤ B) ∧
    (∃ B_x ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ B_x) ∧
    (∃ B_f ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |f (x t) (a_hat t) t - f (x t) a t| ≤ B_f) ∧
    IntegrableOn (fun t ↦ (f (x t) (a_hat t) t - f (x t) a t) ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ ‖v_hat t - v_bar t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ ‖a_hat t - a_bar t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ ‖v_hat t - a_hat t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ s t ^ 2) (Ici (0 : ℝ)) volume ∧
    Tendsto s atTop (𝓝 0) ∧
    Tendsto (fun t ↦ x t - x_d t) atTop (𝓝 0) := by
  have hD₁ : 0 < D₁ := hT.1
  have hk_pos : 0 < k := by linarith
  obtain ⟨δ, c_u, c_v, ε, hδ_pos, _, hcv_pos, hε_pos, h1mε_pos, hβcu_ρ, hμ_pos,
      hcu_eq, hcv_eq, hprod⟩ :=
    elastic_av_params hD₁ hγ hβ hk_lo hk_hi hρ_hi hμ
  set f_tilde : ℝ → ℝ := fun t ↦ f (x t) (a_hat t) t - f (x t) a t
  set N : ℝ → ℝ := fun t ↦ 1 + μ * ‖α (x t) t‖ ^ 2
  set V : ℝ → ℝ := fun τ ↦
    (1 / (2 * γ)) * (‖v_hat τ - a‖ ^ 2 + ‖v_bar τ - a‖ ^ 2 +
      ‖a_hat τ - v_hat τ‖ ^ 2 + (1 + δ) * ‖a_bar τ - a_hat τ‖ ^ 2)
  set V' : ℝ → ℝ := fun t ↦
    -⟪a_hat t - a, α (x t) t⟫ * f_tilde t - (β * N t / γ) * ‖a_hat t - v_hat t‖ ^ 2 -
      ((1 + δ) * 2 * k * β * N t / γ) * ‖a_hat t - a_bar t‖ ^ 2 +
      2 * f_tilde t * ⟪a_hat t - v_hat t, α (x t) t⟫ +
      ((1 + δ) * β * N t / γ) * ⟪a_hat t - a_bar t, v_hat t - a_hat t⟫ +
      (k * β * N t / γ) * ⟪a_hat t - v_hat t, a_bar t - a_hat t⟫ -
      (ρ / γ) * ‖v_hat t - v_bar t‖ ^ 2 - (ρ / γ) * ⟪a_hat t - v_hat t, v_bar t - v_hat t⟫
  set g : ℝ → ℝ := fun t ↦
    (ε / D₁) * f_tilde t ^ 2 + (ρ / (2 * γ)) * ‖v_hat t - v_bar t‖ ^ 2 +
      (β * c_v / (2 * γ)) * ‖a_hat t - a_bar t‖ ^ 2 +
      ((β * c_u - ρ) / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2
  have hV_nn : ∀ t ≥ (0 : ℝ), 0 ≤ V t := fun t _ ↦ by dsimp [V]; positivity
  have hV_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt V (V' t) t := fun t ht ↦
    hasDerivAt_av_lyapunov hγ (hv_deriv t ht) (hvbar_deriv t ht) (ha_deriv t ht)
      (habar_deriv t ht)
  have ha_cont : ContinuousOn a_hat (Ici (0 : ℝ)) := fun t ht ↦
    (ha_deriv t ht).continuousAt.continuousWithinAt
  have habar_cont : ContinuousOn a_bar (Ici (0 : ℝ)) := fun t ht ↦
    (habar_deriv t ht).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v_hat (Ici (0 : ℝ)) := fun t ht ↦
    (hv_deriv t ht).continuousAt.continuousWithinAt
  have hvbar_cont : ContinuousOn v_bar (Ici (0 : ℝ)) := fun t ht ↦
    (hvbar_deriv t ht).continuousAt.continuousWithinAt
  have hN_cont : ContinuousOn N (Ici (0 : ℝ)) :=
    continuousOn_const.add (continuousOn_const.mul (hα_cont.norm.pow 2))
  have hV'_cont : ContinuousOn V' (Ici (0 : ℝ)) :=
    (((((((((ha_cont.sub (continuousOn_const (c := a))).inner hα_cont).neg.mul hf_cont).sub
      (((continuousOn_const.mul hN_cont).div_const γ).mul
        ((ha_cont.sub hv_cont).norm.pow 2))).sub
      (((continuousOn_const.mul hN_cont).div_const γ).mul
        ((ha_cont.sub habar_cont).norm.pow 2))).add
      ((continuousOn_const.mul hf_cont).mul ((ha_cont.sub hv_cont).inner hα_cont))).add
      (((continuousOn_const.mul hN_cont).div_const γ).mul
        ((ha_cont.sub habar_cont).inner (hv_cont.sub ha_cont)))).add
      (((continuousOn_const.mul hN_cont).div_const γ).mul
        ((ha_cont.sub hv_cont).inner (habar_cont.sub ha_cont)))).sub
      (continuousOn_const.mul ((hv_cont.sub hvbar_cont).norm.pow 2))).sub
      (continuousOn_const.mul ((ha_cont.sub hv_cont).inner (hvbar_cont.sub hv_cont)))
  have hg_cont : ContinuousOn g (Ici (0 : ℝ)) :=
    (((continuousOn_const.mul (hf_cont.pow 2)).add
      (continuousOn_const.mul ((hv_cont.sub hvbar_cont).norm.pow 2))).add
      (continuousOn_const.mul ((ha_cont.sub habar_cont).norm.pow 2))).add
      (continuousOn_const.mul ((ha_cont.sub hv_cont).norm.pow 2))
  have hdec : ∀ t ≥ (0 : ℝ), V' t ≤ -g t := fun t _ ↦ by
    have hf_part := elastic_f_part_le (a_hat t - a) (a_hat t - v_hat t) (α (x t) t)
      (ft := f_tilde t) hD₁ h1mε_pos (hT.sq_div_le_mul_inner (x t) (a_hat t) t) hprod
    have huv_part := elastic_uv_part_le (a_hat t) (a_bar t) (v_hat t) (α (x t) t)
      hβ hγ hk_pos hδ_pos hμ_pos.le hcv_pos hcu_eq hcv_eq
      (rfl : N t = 1 + μ * ‖α (x t) t‖ ^ 2)
    have hvw_part := elastic_vw_part_le (a_hat t) (v_hat t) (v_bar t) hρ_pos hγ
    have hrhs : -(β * c_u / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2 +
        (ρ / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2 =
        -((β * c_u - ρ) / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2 := by ring
    dsimp only [V', g]; linarith [hf_part, huv_part, hvw_part, hrhs]
  obtain ⟨hV_le, hg_int, _⟩ := lyapunov_nonneg_antitone_and_integrableOn hV_nn hV_deriv
    hV'_cont hg_cont (fun t _ ↦ by dsimp [g]; positivity) hdec
  have hf_L2 : IntegrableOn (fun t ↦ f_tilde t ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul (div_pos hε_pos hD₁) (hf_cont.pow 2) (fun _ _ ↦ sq_nonneg _)
      (fun t _ ↦ by dsimp [g]; linarith [show 0 ≤ (ρ / (2 * γ)) * ‖v_hat t - v_bar t‖ ^ 2 +
        (β * c_v / (2 * γ)) * ‖a_hat t - a_bar t‖ ^ 2 +
        ((β * c_u - ρ) / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2 by positivity]) hg_int
  have hvb_L2 : IntegrableOn (fun t ↦ ‖v_hat t - v_bar t‖ ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul (by positivity : 0 < ρ / (2 * γ))
      ((hv_cont.sub hvbar_cont).norm.pow 2) (fun _ _ ↦ sq_nonneg _)
      (fun t _ ↦ by dsimp [g]; linarith [show 0 ≤ (ε / D₁) * f_tilde t ^ 2 +
        (β * c_v / (2 * γ)) * ‖a_hat t - a_bar t‖ ^ 2 +
        ((β * c_u - ρ) / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2 by positivity]) hg_int
  have hab_L2 : IntegrableOn (fun t ↦ ‖a_hat t - a_bar t‖ ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul (by positivity : 0 < β * c_v / (2 * γ))
      ((ha_cont.sub habar_cont).norm.pow 2) (fun _ _ ↦ sq_nonneg _)
      (fun t _ ↦ by dsimp [g]; linarith [show 0 ≤ (ε / D₁) * f_tilde t ^ 2 +
        (ρ / (2 * γ)) * ‖v_hat t - v_bar t‖ ^ 2 +
        ((β * c_u - ρ) / (2 * γ)) * ‖a_hat t - v_hat t‖ ^ 2 by positivity]) hg_int
  have hav_L2 : IntegrableOn (fun t ↦ ‖v_hat t - a_hat t‖ ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul (f := fun t ↦ ‖v_hat t - a_hat t‖ ^ 2)
      (by positivity : 0 < (β * c_u - ρ) / (2 * γ)) ((hv_cont.sub ha_cont).norm.pow 2)
      (fun _ _ ↦ sq_nonneg _) (fun t _ ↦ by
        rw [norm_sub_rev (v_hat t) (a_hat t)]
        dsimp [g]; linarith [show 0 ≤ (ε / D₁) * f_tilde t ^ 2 +
          (ρ / (2 * γ)) * ‖v_hat t - v_bar t‖ ^ 2 +
          (β * c_v / (2 * γ)) * ‖a_hat t - a_bar t‖ ^ 2 by positivity]) hg_int
  set B_p : ℝ := Real.sqrt (2 * γ * V 0)
  have hp_bd : ∀ t ≥ (0 : ℝ),
      ‖v_hat t - a‖ ≤ B_p ∧ ‖v_bar t - a‖ ≤ B_p ∧
      ‖a_hat t - v_hat t‖ ≤ B_p ∧ ‖v_hat t - a_hat t‖ ≤ B_p ∧ ‖a_bar t - a_hat t‖ ≤ B_p ∧
      ‖a_hat t - a‖ ≤ 2 * B_p ∧ ‖a_bar t - a‖ ≤ 3 * B_p := fun t ht ↦
    elastic_sublevel_bounds (v_hat t) (v_bar t) (a_hat t) (a_bar t) a hγ hδ_pos.le rfl (hV_le t ht)
  have hB_d : 0 ≤ B_d := (norm_nonneg (x_d 0)).trans (hx_d 0 le_rfl)
  obtain ⟨⟨B_s, hB_s_nn, hs_bd⟩, hx_bd, hf_bd, hs_L2, hs_lim, hx_lim⟩ :=
    errorModel_convergence_of_integrableOn hη hsys hB_d hx_d
      (fun t ht ↦ (hp_bd t ht).2.2.2.2.2.1) hf_loc hs_deriv hf_cont hf_L2
  set B : ℝ := max B_s (3 * B_p)
  have hB_nn : 0 ≤ B := le_max_of_le_left hB_s_nn
  have hB_p_nn : 0 ≤ B_p := Real.sqrt_nonneg _
  refine ⟨⟨B, hB_nn, fun t ht ↦ ?_⟩,
    hx_bd, hf_bd, hf_L2, hvb_L2, hab_L2, hav_L2, hs_L2, hs_lim, hx_lim⟩
  rcases hp_bd t ht with ⟨hv_le, hvb_le, _, hva_le, hab_le, ha_le, habar_le⟩
  exact ⟨(hs_bd t ht).trans (le_max_left _ _),
    (hv_le.trans (by linarith)).trans (le_max_right _ _),
    (hvb_le.trans (by linarith)).trans (le_max_right _ _),
    (ha_le.trans (by linarith)).trans (le_max_right _ _),
    habar_le.trans (le_max_right _ _),
    (hva_le.trans (by linarith)).trans (le_max_right _ _),
    (hab_le.trans (by linarith)).trans (le_max_right _ _)⟩

/-- **Non-degenerate nonlinear boundary witness for `elastic_higherOrder_av_convergence`**:
instantiates every hypothesis of `elastic_higherOrder_av_convergence` at the critical boundary
`k = 1 / 3` (`1 / 3 ≤ k < 1`) with `m = 0`, `p = 2`, `lam = 1`, `η = 1`, `γ = 1`, `β = 3`,
`ρ = 1` (`0 < ρ < β * (1 - k) = 2`), single-layer nonlinear plant
`f(x, θ, t) = 2 * ⟪e₀, θ⟫ + (1 / 2) * sin ⟪e₀, θ⟫` (`D₁ = 5 / 2`), `μ = 6`
(`μ > 2 * γ * D₁ / (β * (1 - k)) = 5 / 2`), nonzero parameter `a = e₀ + e₁`, and non-constant
trajectories `(x, x_d, s, a_hat, a_bar, v_hat, v_bar)` with `v_hat t ≠ v_bar t`,
`a_hat t ≠ a_bar t`, and `v_hat t ≠ a_hat t` for all `t ≥ 0`. -/
theorem elastic_higherOrder_av_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
      (α : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 2))
      (x x_d : ℝ → EuclideanSpace ℝ (Fin 1))
      (s : ℝ → ℝ)
      (a_hat a_bar v_hat v_bar : ℝ → EuclideanSpace ℝ (Fin 2))
      (a : EuclideanSpace ℝ (Fin 2))
      (lam D₁ η γ β ρ k μ B_d : ℝ),
      k = 1 / 3 ∧ a ≠ 0 ∧
      (∀ t ≥ (0 : ℝ), v_hat t ≠ v_bar t ∧ a_hat t ≠ a_bar t ∧ v_hat t ≠ a_hat t) ∧
      IsTyukinMonotone f α a D₁ ∧
      0 < η ∧ 0 < γ ∧ 0 < β ∧ 0 < ρ ∧ (1 / 3 : ℝ) ≤ k ∧ k < 1 ∧
      ρ < β * (1 - k) ∧ 2 * γ * D₁ / (β * (1 - k)) < μ ∧
      IsSlidingSystem lam x x_d s ∧
      (∀ t ≥ (0 : ℝ), ‖x_d t‖ ≤ B_d) ∧
      IsLocallyBoundedUniformlyInTime f ∧
      (∀ t ≥ (0 : ℝ), HasDerivAt s (-η * s t + (f (x t) (a_hat t) t - f (x t) a t)) t) ∧
      (∀ t ≥ (0 : ℝ), HasDerivAt v_hat
        (-(γ * (f (x t) (a_hat t) t - f (x t) a t)) • α (x t) t + ρ • (v_bar t - v_hat t)) t) ∧
      (∀ t ≥ (0 : ℝ), HasDerivAt v_bar (ρ • (v_hat t - v_bar t)) t) ∧
      (∀ t ≥ (0 : ℝ), HasDerivAt a_hat
        ((β * (1 + μ * ‖α (x t) t‖ ^ 2)) • (v_hat t - a_hat t) +
          (k * β * (1 + μ * ‖α (x t) t‖ ^ 2)) • (a_bar t - a_hat t)) t) ∧
      (∀ t ≥ (0 : ℝ), HasDerivAt a_bar
        ((k * β * (1 + μ * ‖α (x t) t‖ ^ 2)) • (a_hat t - a_bar t)) t) ∧
      ContinuousOn (fun t ↦ f (x t) (a_hat t) t - f (x t) a t) (Ici (0 : ℝ)) ∧
      ContinuousOn (fun t ↦ α (x t) t) (Ici (0 : ℝ)) ∧
      Tendsto s atTop (𝓝 0) ∧
      Tendsto (fun t ↦ x t - x_d t) atTop (𝓝 0) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let e_x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let a : EuclideanSpace ℝ (Fin 2) := e₀ + e₁
  let f_m : ℝ → ℝ := fun u ↦ 2 * u + (1 / 2 : ℝ) * Real.sin u
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
    fun _ θ _ ↦ f_m ⟪e₀, θ⟫
  let α : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ e₀
  let x_d : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ Real.exp (-2 * t) • e_x
  let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (Real.exp (-2 * t) + Real.exp (-t)) • e_x
  let s : ℝ → ℝ := fun t ↦ Real.exp (-t)
  let v_hat : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ e₀ + Real.exp (-2 * t) • e₁
  let v_bar : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ e₀ - Real.exp (-2 * t) • e₁
  let a_hat : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ e₀ + ((35 / 27 : ℝ) * Real.exp (-2 * t)) • e₁
  let a_bar : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ e₀ + ((49 / 27 : ℝ) * Real.exp (-2 * t)) • e₁
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he_x_norm : ‖e_x‖ = 1 := by simp [e_x, PiLp.norm_single]
  have he_orth : ⟪e₀, e₁⟫ = 0 := by simp [e₀, e₁, PiLp.inner_apply, PiLp.single_apply]
  have he₀_self : ⟪e₀, e₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  have ha_ne : a ≠ 0 := by
    intro h0
    have : a 0 = 0 := by rw [h0]; rfl
    simp [a, e₀, e₁] at this
  have hdistinct : ∀ t ≥ (0 : ℝ), v_hat t ≠ v_bar t ∧ a_hat t ≠ a_bar t ∧ v_hat t ≠ a_hat t :=
    fun t _ ↦ by
      have hexp : 0 < Real.exp (-(2 * t)) := Real.exp_pos _
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · have h1 : (v_hat t) 1 = (v_bar t) 1 := congrArg (fun w ↦ w 1) h
        simp [v_hat, v_bar, e₀, e₁] at h1; linarith
      · have h1 : (a_hat t) 1 = (a_bar t) 1 := congrArg (fun w ↦ w 1) h
        simp [a_hat, a_bar, e₀, e₁] at h1
      · have h1 : (v_hat t) 1 = (a_hat t) 1 := congrArg (fun w ↦ w 1) h
        simp [v_hat, a_hat, e₀, e₁] at h1; norm_num at h1
  have hT : IsTyukinMonotone f α a (5 / 2) := by
    have h0 := isTyukinMonotone_of_singleLayer (n := 1) (lam := fun _ _ ↦ (1 : ℝ)) (φ := α)
      (f_m := fun _ u _ ↦ f_m u) (L := 5 / 2) (by norm_num)
      (fun _ _ u v huv ↦ by
        have hsin := neg_le_of_abs_le
          ((Real.abs_sin_sub_sin_le v u).trans_eq (abs_of_nonneg (sub_nonneg.mpr huv)))
        dsimp [f_m]; linarith)
      (fun _ _ u v ↦ by
        have hsin := Real.abs_sin_sub_sin_le u v
        have hrew : f_m u - f_m v = 2 * (u - v) + (1 / 2 : ℝ) * (Real.sin u - Real.sin v) := by
          dsimp [f_m]; ring
        rw [hrew]
        calc |2 * (u - v) + (1 / 2 : ℝ) * (Real.sin u - Real.sin v)|
            ≤ |2 * (u - v)| + |(1 / 2 : ℝ) * (Real.sin u - Real.sin v)| := abs_add_le _ _
          _ = 2 * |u - v| + (1 / 2 : ℝ) * |Real.sin u - Real.sin v| := by
              rw [abs_mul, abs_mul]; norm_num
          _ ≤ (5 / 2 : ℝ) * |u - v| := by linarith) a
    simpa [f, α] using h0
  have hf_loc : IsLocallyBoundedUniformlyInTime f := fun R hR ↦
    ⟨2 * R + 1 / 2, by positivity, fun _ θ _ hθ _ _ ↦ by
      have h1 : |⟪e₀, θ⟫| ≤ R := by
        calc |⟪e₀, θ⟫| ≤ ‖e₀‖ * ‖θ‖ := abs_real_inner_le_norm _ _
          _ ≤ R := by rw [he₀_norm, one_mul]; exact hθ
      have h2 := Real.abs_sin_le_one ⟪e₀, θ⟫
      dsimp [f, f_m]
      calc |2 * ⟪e₀, θ⟫ + (1 / 2 : ℝ) * Real.sin ⟪e₀, θ⟫|
          ≤ |2 * ⟪e₀, θ⟫| + |(1 / 2 : ℝ) * Real.sin ⟪e₀, θ⟫| := abs_add_le _ _
        _ = 2 * |⟪e₀, θ⟫| + (1 / 2 : ℝ) * |Real.sin ⟪e₀, θ⟫| := by
            rw [abs_mul, abs_mul]; norm_num
        _ ≤ 2 * R + 1 / 2 := by linarith⟩
  have hsys : IsSlidingSystem 1 x x_d s := by
    rw [isSlidingSystem_iff]
    refine ⟨zero_lt_one, fun k ↦ Fin.elim0 k, fun t _ ↦ ?_⟩
    rw [Fin.sum_univ_one]
    simp [x, x_d, e_x, s, add_smul]
  have hx_d : ∀ t ≥ (0 : ℝ), ‖x_d t‖ ≤ 1 := fun t ht ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), he_x_norm, mul_one]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hf_zero : ∀ t : ℝ, f (x t) (a_hat t) t - f (x t) a t = 0 := fun t ↦ by
    have h1 : ⟪e₀, a_hat t⟫ = 1 := by
      dsimp [a_hat]; rw [inner_add_right, inner_smul_right, he₀_self, he_orth]; ring
    have h2 : ⟪e₀, a⟫ = 1 := by dsimp [a]; rw [inner_add_right, he₀_self, he_orth, add_zero]
    dsimp [f]; rw [h1, h2, sub_self]
  have hexp1 : ∀ t : ℝ, HasDerivAt (fun r ↦ Real.exp (-r)) (-Real.exp (-t)) t := fun t ↦ by
    simpa using (hasDerivAt_id t).neg.exp
  have hexp2 : ∀ t : ℝ, HasDerivAt (fun r ↦ Real.exp (-2 * r)) (-2 * Real.exp (-2 * t)) t :=
    fun t ↦ by
      refine (((hasDerivAt_id t).const_mul (-2 : ℝ)).exp).congr_deriv ?_; dsimp [id]; ring
  have hs_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt s (-(1 : ℝ) * s t + (f (x t) (a_hat t) t - f (x t) a t)) t := fun t _ ↦ by
    refine (hexp1 t).congr_deriv ?_; rw [hf_zero t]; dsimp [s]; ring
  have hv_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt v_hat
      (-((1 : ℝ) * (f (x t) (a_hat t) t - f (x t) a t)) • α (x t) t +
        (1 : ℝ) • (v_bar t - v_hat t)) t := fun t _ ↦ by
    refine ((hasDerivAt_const t e₀).fun_add ((hexp2 t).smul_const e₁)).congr_deriv ?_
    rw [hf_zero t]; dsimp [v_hat, v_bar]; ext i; simp; ring
  have hvbar_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt v_bar ((1 : ℝ) • (v_hat t - v_bar t)) t :=
    fun t _ ↦ by
      refine ((hasDerivAt_const t e₀).fun_sub ((hexp2 t).smul_const e₁)).congr_deriv ?_
      dsimp [v_hat, v_bar]; ext i; simp; ring
  have ha_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt a_hat
      (((3 : ℝ) * (1 + (6 : ℝ) * ‖α (x t) t‖ ^ 2)) • (v_hat t - a_hat t) +
        ((1 / 3 : ℝ) * (3 : ℝ) * (1 + (6 : ℝ) * ‖α (x t) t‖ ^ 2)) • (a_bar t - a_hat t)) t :=
    fun t _ ↦ by
      refine ((hasDerivAt_const t e₀).fun_add
        (((hexp2 t).const_mul (35 / 27 : ℝ)).smul_const e₁)).congr_deriv ?_
      have hn : ‖α (x t) t‖ ^ 2 = 1 := by dsimp [α]; rw [he₀_norm, one_pow]
      rw [hn]; dsimp [v_hat, a_hat, a_bar]; ext i; simp; ring
  have habar_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt a_bar
      (((1 / 3 : ℝ) * (3 : ℝ) * (1 + (6 : ℝ) * ‖α (x t) t‖ ^ 2)) • (a_hat t - a_bar t)) t :=
    fun t _ ↦ by
      refine ((hasDerivAt_const t e₀).fun_add
        (((hexp2 t).const_mul (49 / 27 : ℝ)).smul_const e₁)).congr_deriv ?_
      have hn : ‖α (x t) t‖ ^ 2 = 1 := by dsimp [α]; rw [he₀_norm, one_pow]
      rw [hn]; dsimp [a_hat, a_bar]; ext i; simp; ring
  have hf_cont : ContinuousOn (fun t ↦ f (x t) (a_hat t) t - f (x t) a t) (Ici (0 : ℝ)) := by
    simpa [hf_zero] using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Ici 0))
  have hα_cont : ContinuousOn (fun t ↦ α (x t) t) (Ici (0 : ℝ)) := continuousOn_const
  have hconv := elastic_higherOrder_av_convergence hT
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hsys hx_d hf_loc hs_deriv hv_deriv hvbar_deriv ha_deriv
    habar_deriv hf_cont hα_cont
  exact ⟨f, α, x, x_d, s, a_hat, a_bar, v_hat, v_bar, a, 1, 5 / 2, 1, 1, 3, 1, 1 / 3, 6, 1,
    rfl, ha_ne, hdistinct, hT, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, hsys, hx_d, hf_loc, hs_deriv,
    hv_deriv, hvbar_deriv, ha_deriv, habar_deriv, hf_cont, hα_cont,
    hconv.2.2.2.2.2.2.2.2.1, hconv.2.2.2.2.2.2.2.2.2⟩

end HigherOrderElastic

end Papers.arxiv_1912_13154
